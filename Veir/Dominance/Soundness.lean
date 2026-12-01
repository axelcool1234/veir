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
    (point : InsertPoint)
    (irCtx : WfIRContext OpCode)
    (h : normalizeInsertPoint region point irCtx = some point')
    : ∃ block block', point.block! irCtx.raw = some block 
      ∧ point'.block! irCtx.raw = some block'
      ∧ (IRNode.block block').Ancestor (.block block) irCtx := by
  rw [normalizeInsertPoint] at h

theorem properlyDominates_sound (dominator dominated : BlockPtr)
  (domInfo : DominanceInfo)
  (irCtx : WfIRContext OpCode) 
  : BlockPtr.properlyDominates dominator dominated domInfo irCtx ↔ BlockPtr.ProperlyDominates dominator dominated irCtx true := by
    rw [BlockPtr.properlyDominates, InsertPoint.properlyDominates, InsertPoint.atStart!_eq]
    constructor
    · intro h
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
