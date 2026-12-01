import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5218 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
  have hxh : (fun i : Fin 7 => decide (i = 0 ∨ i = 1)) ∈
      @Finset.filter (Fin 7 → Bool) (fun x => InHull 4 rel x) (fun x => Classical.propDecidable (InHull 4 rel x))
        Finset.univ := by
    refine Iff.mpr (@Finset.mem_filter _ (fun x => InHull 4 rel x)
      (fun x => Classical.propDecidable (InHull 4 rel x)) Finset.univ _) ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = (fun _ : Fin 7 => false) then (3 : ZMod 4)
      else if p = (fun i : Fin 7 => decide (i = 0)) then 1
      else if p = (fun i : Fin 7 => decide (i = 1)) then 1 else 0, ?_, ?_⟩
    · decide
    · intro i; fin_cases i <;> decide
  have hxr : (fun i : Fin 7 => decide (i = 0 ∨ i = 1)) ∉ rel := by
    decide
  exact hxr ((Finset.ext_iff.mp h _).2 hxh)
