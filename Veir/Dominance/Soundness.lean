module

public import Veir.Dominance.Basic
public import Veir.IR.Dominance

-- TODO: Remove these and make `_eq` definitions
import all Veir.Dominance.Basic
import all Veir.IR.Dominance
import all Veir.IR.Basic
import all Veir.IRNesting

open Veir

theorem getFirstOp_some (bb : BlockPtr) (ctx : WfIRContext OpCode) :
    bb.getFirstOp! ctx.raw = some op → op.getParent! ctx.raw = bb := by
  intro h
  obtain ⟨array, hChain⟩ := ctx.wellFormed.opChain bb (BlockPtr.inBounds_of_getFirstOp!_eq_some h)
  apply hChain.opParent
  replace h := hChain.first.symm.trans h
  exact Array.mem_of_getElem? h

theorem getFirstOp_some_eq (bb₁ bb₂ : BlockPtr) (ctx : WfIRContext OpCode) :
    bb₁.getFirstOp! ctx.raw = some op ∧ bb₂.getFirstOp! ctx.raw = some op → bb₁ = bb₂ := by
  intro ⟨h₁, h₂⟩
  replace h₁ := getFirstOp_some bb₁ ctx h₁
  replace h₂ := getFirstOp_some bb₂ ctx h₂
  rw [h₁] at h₂
  injections

theorem insertPointStart_eq (bb₁ bb₂ : BlockPtr) (ctx : WfIRContext OpCode) :
    InsertPoint.atStart! bb₁ ctx.raw = InsertPoint.atStart! bb₂ ctx.raw ↔ bb₁ = bb₂ := by
  constructor
  · intro h
    simp only [InsertPoint.atStart!_eq] at h
    cases h₁ : bb₁.getFirstOp! ctx.raw <;> cases h₂ : bb₂.getFirstOp! ctx.raw <;> simp only [h₁, h₂] at h <;> injections
    subst_eqs
    apply getFirstOp_some_eq bb₁ bb₂ ctx
    constructor <;> assumption
  · intro h
    rw [h]

theorem normalizeInsertPoint_eq_Ancestor
    (region : RegionPtr)
    (descendentP : InsertPoint)
    (irCtx : WfIRContext OpCode)
    (h : normalizeInsertPoint region descendentP irCtx = some ancestorP)
    : ∃ ancestorBB descendentBB, ancestorP.block! irCtx.raw = some ancestorBB
      ∧ descendentP.block! irCtx.raw = some descendentBB 
      ∧ (IRNode.block ancestorBB).Ancestor (.block descendentBB) irCtx := by
  -- Establish this is an induction proof
  apply normalizeInsertPoint.partial_correctness region irCtx _ _ descendentP ancestorP h
  clear h descendentP ancestorP
  intro recur ih descendentP ancestorP h
  -- descendent insert point must have a block `descendentBB`
  cases hDescendentBB : descendentP.block! irCtx.raw with
  | none => simp [hDescendentBB] at h
  | some descendentBB => 
    simp [hDescendentBB] at h
    -- `descendentBB` must have a region `parent`
    cases hDescendentParent : descendentBB.getParent! irCtx.raw with
    | none => simp [hDescendentParent] at h
    | some parent =>
      simp [hDescendentParent] at h
      by_cases hDescendentParentEqRegion : parent = region
      -- Proof for when ancestorBB and descendentBB belong to the same region, `parent`
      · simp [hDescendentParentEqRegion] at h
        exists descendentBB, descendentBB
        constructor
        · simp [←h, hDescendentBB]
        · constructor
          · rfl
          · rw [IRNode.Ancestor]
            exists [descendentBB]
            exact IRNode.ParentPath.single
      -- Induction case for when ancestorBB does not belong in the same region as descendentBB
      · simp [hDescendentParentEqRegion] at h
        -- descendentBB's region `parent` must belong to some op `parentOp`
        -- We must then prove that `parentOp` belongs to a block `parentOpBlock` 
        -- of which ancestorBB is an ancestor of
        /-
              ancestorBB
                ┌───┐
                │   │
                └─┬─┘
                  ▼
             parentOpBlock
          ┌─────────────────┐
          │    parentOp     │
          │┌───────────────┐│
          ││    parent     ││
          ││┌─────────────┐││
          │││descendentBB │││
          │││    ┌───┐    │││
          │││    │   │    │││
          │││    └───┘    │││
          ││└─────────────┘││
          │└───────────────┘│
          └─────────────────┘
        -/
        cases hParentOp : parent.getParent! irCtx.raw with
        | none => simp [hParentOp] at h
        | some parentOp =>
          simp [hParentOp] at h
          obtain ⟨ancestorBB, parentOpBlock, hAncestorBlock, hParentOpBlock, hAncestorParentOpBlock⟩ := 
            ih (.before parentOp) ancestorP h
          exists ancestorBB, descendentBB 
          constructor
          · assumption
          · constructor
            · rfl
            · exact hAncestorParentOpBlock
                |>.trans (.of_parent (child := .operation parentOp) (by simp [←InsertPoint.block!_before_eq, hParentOpBlock]))
                |>.trans (.of_parent (child := .region parent) (by simp [hParentOp]))
                |>.trans (.of_parent (child := .block descendentBB) (by simp [hDescendentParent]))

theorem properlyDominates_sound (dominator dominated : BlockPtr)
  (domInfo : DominanceInfo)
  (irCtx : WfIRContext OpCode) 
  : BlockPtr.properlyDominates dominator dominated domInfo irCtx ↔ BlockPtr.ProperlyDominates dominator dominated irCtx true := by
    rw [BlockPtr.properlyDominates, InsertPoint.properlyDominates] -- InsertPoint.atStart!_eq]
    generalize hDominatorStart : InsertPoint.atStart! dominator irCtx.raw = dominatorStart
    generalize hDominatedStart : InsertPoint.atStart! dominated irCtx.raw = dominatedStart
    constructor
    · -- properlyDominates -> ProperlyDominates
      intro h
      -- dominator's insert point `dominatorStart` must give a block
      cases hDominatorBlock : dominatorStart.block! irCtx.raw with
      | none => simp [hDominatorBlock] at h
      | some dominatorBlock =>
        simp [hDominatorBlock] at h
        -- dominator's block `dominatorBlock` must give a parent region
        cases hDominatorParent : dominatorBlock.getParent! irCtx.raw with
        | none => simp [hDominatorParent] at h
        | some dominatorParent =>
          simp [hDominatorParent] at h
          by_cases hStartEq : dominatorStart = dominatedStart
          · -- `dominator` and `dominated` are from the exact same point in the program.
            -- Proper dominance can only be true in this case if its in a graph region
            simp [hStartEq] at h
            have hDominatorEqDominatorBlock : dominator = dominatorBlock := by
              simp [←hDominatorStart, irCtx.wellFormed] at hDominatorBlock
              exact hDominatorBlock
            apply BlockPtr.ProperlyDominates.AncestorDominatedInRegion dominatorBlock dominatorParent
            · -- Trivial: Is dominator an ancestor of itself?
              simp [insertPointStart_eq, ←hDominatorStart, ←hDominatedStart] at hStartEq
              simp [←hStartEq, hDominatorEqDominatorBlock]
            · -- We know proper dominance is only true if its in a graph region.
              apply BlockPtr.ProperlyDominatesInRegion.Graph
              rw [BlockPtr.ProperlyDominatesInGraphRegion]
              constructor
              · -- Trivial: Is `dominator`'s parent `dominatorParent`?
                rw [←hDominatorParent]
                congr
              · constructor
                · -- Trivial: Is `dominatorBlock`'s parent `dominatorParent`?
                  congr
                · -- Proper dominance is true if the region is not SSA.
                  -- This was already determined earlier.
                  exact h
          · -- `dominator` and `dominated` are not from the same point in the program.
            -- That means proper dominance is possible in both SSA and graph regions here.
            simp [hStartEq] at h
            -- `dominated` must have an ancestor that belongs in the same region `dominator`
            -- belongs in (this region is `dominatorParent`)
            cases hNormalize : normalizeInsertPoint dominatorParent dominatedStart irCtx with
            | none => simp [hNormalize] at h
            | some dominatedAncestorPoint =>
              simp [hNormalize] at h
              -- This ancestor must give a block
              cases hDominatedAncestorBlock : dominatedAncestorPoint.block! irCtx.raw with
              | none => simp [hDominatedAncestorBlock] at h
              | some dominatedAncestorBlock => 
                simp [hDominatedAncestorBlock] at h
                by_cases hStartEqAncestorPoint : dominatorStart = dominatedAncestorPoint
                · -- If `dominated`'s ancestor is `dominator`, then it is trivially the case
                  -- that `dominator` properly dominates `dominated`.
                  simp [hStartEqAncestorPoint] at h
                  sorry
                · simp [hStartEqAncestorPoint] at h
                  by_cases hDominatorBlockEqAncestorBlock : dominatorBlock = dominatedAncestorBlock
                  · -- If `dominated`'s ancestor is `dominatorBlock`, then it is trivially the case
                    -- that `dominator` properly dominates `dominated`.
                    simp [hDominatorBlockEqAncestorBlock] at h
                    obtain h | h := h
                    · -- Proper dominance in a graph region
                      apply BlockPtr.ProperlyDominates.AncestorDominatedInRegion dominatorBlock -- TODO: Unsure if `dominatorBlock` is right
                      · have hNormalize' := normalizeInsertPoint_eq_Ancestor dominatorParent _ irCtx hNormalize
                        obtain ⟨ancestorB, descendentB, hAncestorP, hDescendentP, hAncestor⟩ := 
                          normalizeInsertPoint_eq_Ancestor dominatorParent _ irCtx hNormalize
                        simp [hDominatorBlockEqAncestorBlock]
                        -- TODO: Some sort of transitivity needs to be exploited here
                        sorry
                      · sorry
                    · -- Proper dominance in an SSA region
                      sorry
                  · simp [hDominatorBlockEqAncestorBlock] at h
                    sorry
    · intro h
      sorry

theorem dominates_sound (dominator dominated : BlockPtr)
  (domInfo : DominanceInfo)
  (irCtx : WfIRContext OpCode) 
  : BlockPtr.dominates dominator dominated domInfo irCtx ↔ BlockPtr.Dominates dominator dominated irCtx := by
  constructor
  · intro h
    rw [BlockPtr.Dominates]
    rw [BlockPtr.dominates, InsertPoint.dominates, Bool.or_eq_true] at h
    obtain h | h := h
    · rw [decide_eq_true_eq, insertPointStart_eq] at h
      left
      exact h
    · rw [←BlockPtr.properlyDominates, properlyDominates_sound] at h
      right
      exact h
  · intro h
    rw [BlockPtr.dominates, InsertPoint.dominates, Bool.or_eq_true]
    obtain h | h := h
    · rw [h]
      simp
    · rw [←BlockPtr.properlyDominates]
      rw [properlyDominates_sound]
      right
      exact h

-- RPO Proofs
namespace Veir

def DominanceInfo.RpoDecreases (info : DominanceInfo) : Prop :=
  ∃ index : BlockPtr → Nat,
    ∀ (block next : BlockPtr) (blockInfo : BlockDominanceInfo),
      info.get? block = some blockInfo →
      blockInfo.nextInReversePostOrder = some next →
      index next < index block

theorem DominanceAnalysis.rpoDecreases
    (top : OperationPtr) (irCtx : WfIRContext OpCode)
    (hCFG : irCtx.successorsHaveSameParent = true) :
    (DominanceAnalysis top irCtx).RpoDecreases := by
  sorry

end Veir
