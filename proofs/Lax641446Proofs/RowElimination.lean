import Lax641446.RowElimination
import Mathlib.Tactic

namespace Lax641446Proofs.RowElimination
open Lax641446.RowElimination
variable {F : Type} [Field F] {m n : ℕ}

omit [Field F] in
@[simp] theorem tabulate_eq (x : Row F m) : tabulate x = x := by
  funext i
  simp [tabulate,List.get_eq_getElem]

theorem member {B : List (Row F m)} {v : Row F m} (h : v ∈ B) : v ∈ space B :=
  Submodule.subset_span h

theorem space_map (B : List (Row F m)) (g : Row F m →ₗ[F] Row F n) :
    space (B.map g) = (space B).map g := by
  unfold space
  rw [Submodule.map_span]
  congr 1
  exact Set.ext fun _ => List.mem_map

theorem units_full (x : Row F m) : x ∈ space (units F m) := by
  have eq : ∑ i, x i • (Pi.single i (1:F) : Row F m) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [←eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (member (List.mem_ofFn.mpr ⟨i,rfl⟩))

def linearDot (a : Row F m) : Row F m →ₗ[F] F where
  toFun := dot a
  map_add' x y := by simp [dot, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [dot, mul_assoc, Finset.mul_sum]

variable [DecidableEq F]

theorem pivot_mem (B : List (Row F m)) (f : Row F m → F) : pivot B f ∈ space B := by
  unfold pivot
  split
  · exact zero_mem _
  next p h => exact (space B).smul_mem _ (member (List.mem_of_find?_eq_some h))

theorem pivot_one (B : List (Row F m)) (f : Row F m →ₗ[F] F)
    (h : ∃ v ∈ B, f v ≠ 0) : f (pivot B f) = 1 := by
  unfold pivot
  split
  next he =>
    obtain ⟨v,hv,hne⟩ := h
    exact (List.find?_eq_none.mp he v hv (decide_eq_true hne)).elim
  next p he =>
    have found := List.find?_some he
    have hp : f p ≠ 0 := of_decide_eq_true found
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp]

/--
---
conclusion: Lax641446.RowElimination.step
---
Project onto the kernel along the first normalized pivot. The
projection fixes every vector of the old span in the kernel. If no
pivot exists, the entire span is already in the kernel.
-/
theorem step (B : List (Row F m)) (f : Row F m →ₗ[F] F) :
    space (eliminate B f) = space B ⊓ LinearMap.ker f := by
  let g : Row F m →ₗ[F] Row F m := LinearMap.id - f.smulRight (pivot B f)
  simp only [eliminate,tabulate_eq]
  change space (B.map g) = _
  rw [space_map]
  ext x
  rw [Submodule.mem_map,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · rintro ⟨v,hv,rfl⟩
    change v - f v • pivot B f ∈ space B ∧ f (v - f v • pivot B f) = 0
    refine ⟨(space B).sub_mem hv ((space B).smul_mem _ (pivot_mem B _)),?_⟩
    rw [map_sub,map_smul,smul_eq_mul]
    by_cases h : ∃ u ∈ B, f u ≠ 0
    · simp [pivot_one B f h]
    push Not at h
    have sub : space B ≤ LinearMap.ker f := Submodule.span_le.mpr fun u hu =>
      LinearMap.mem_ker.mpr (h u hu)
    simp [LinearMap.mem_ker.mp (sub hv)]
  · rintro ⟨hx,hf⟩
    refine ⟨x,hx,?_⟩
    change x - f x • pivot B f = x
    simp [hf]

theorem fold (A B : List (Row F m)) :
    let C := A.foldl (fun D a => eliminate D (dot a)) B
    C.length = B.length ∧ ∀ x, x ∈ space C ↔ x ∈ space B ∧ ∀ a ∈ A, dot a x = 0 := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    obtain ⟨len,mem⟩ := ih (eliminate B (dot a))
    refine ⟨len.trans (by simp [eliminate]),fun x => ?_⟩
    rw [List.foldl_cons,mem]
    change x ∈ space (eliminate B (linearDot a)) ∧ _ ↔ _
    rw [Lax641446.RowElimination.step,Submodule.mem_inf, LinearMap.mem_ker]
    change (x ∈ space B ∧ dot a x = 0) ∧ _ ↔ _
    simp [and_assoc]

/--
---
conclusion: Lax641446.RowElimination.kernel
---
The coordinate vectors span the ambient space. Each pass intersects
the span with one more kernel and preserves the list length.
-/
theorem kernel (A : List (Row F m)) :
    (solve A).length=m ∧ ∀ x, x ∈ space (solve A) ↔ ∀ a ∈ A, dot a x=0 := by
  obtain ⟨len,mem⟩ := fold A (units F m)
  refine ⟨len.trans (List.length_ofFn),fun x => ?_⟩
  exact (mem x).trans (and_iff_right (units_full x))

end Lax641446Proofs.RowElimination
