import Lax641446.KeyExpansion
import Mathlib.Tactic

namespace Lax641446Proofs.KeyExpansion

open Lax641446.KeyExpansion
variable (B : Blocks)

/--
---
conclusion: Lax641446.KeyExpansion.Blocks.fiber_size
---
The vertices of a block are the images of its local indices under the consecutive numbering.
-/
theorem fiber_size (i : Fin B.keys) : (Finset.univ.filter (fun v => B.key v = i)).card = B.count i := by
  let vertex (j : Fin (B.count i)) := B.number ⟨i,j⟩
  have inj : Function.Injective vertex := by
    intro x y eq
    exact (Sigma.mk.inj_iff.mp (B.number.injective eq)).2.eq
  have range : Finset.univ.filter (fun v => B.key v = i) = Finset.univ.image vertex := by
    apply Finset.ext
    intro v
    constructor
    · intro hv
      have h : B.key v = i := (Finset.mem_filter.mp hv).2
      obtain ⟨⟨k,j⟩,rfl⟩ := B.number.surjective v
      simp only [Blocks.key,Equiv.symm_apply_apply] at h
      subst i
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · intro hv
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [vertex,Blocks.key]⟩
  simp [range,Finset.card_image_of_injective _ inj]

private theorem sum_place {A : Type} [AddCommMonoid A] (f : Fin B.keys → A) :
    ∑ v, B.place f v = ∑ i, f i := by
  have entry (v : Fin B.order) : B.place f v = ∑ i, if B.center i = v then f i else 0 := by
    by_cases h : B.center (B.key v) = v
    · have atKey (i : Fin B.keys) : B.center i = v ↔ i = B.key v :=
        ⟨fun eq => by simpa only [Blocks.key_center] using congrArg B.key eq,fun eq => eq ▸ h⟩
      simp [Blocks.place,h,atKey]
    · have no (i : Fin B.keys) : B.center i ≠ v := by
        intro eq
        apply h
        rw [← eq,Blocks.key_center]
      simp [Blocks.place,h,no]
  simp_rw [entry]
  rw [Finset.sum_comm]
  simp

/--
---
conclusion: Lax641446.KeyExpansion.Blocks.sum_lift
---
For each key, exactly its representative contributes to the vertex sum. Apply this to the two indices.
-/
theorem sum_lift {A : Type} [AddCommMonoid A] (w : Fin B.keys → Fin B.keys → A) :
    ∑ u, ∑ v, B.lift w u v = ∑ i, ∑ j, w i j := by
  rw [Finset.sum_comm]
  simp only [Blocks.lift,sum_place]
  rw [Finset.sum_comm]
  simp only [sum_place]

end Lax641446Proofs.KeyExpansion
