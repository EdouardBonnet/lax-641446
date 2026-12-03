import Lax641446.TowerPoints
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPoints
open Lax641446.TowerPoints
open scoped Classical BigOperators
noncomputable section
variable (K : Type) [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
theorem trace_apply (s : ℕ) (x : K) : trace K s x = x^(2^s)+x := rfl

/--
---
conclusion: Lax641446.TowerPoints.split
---
Frobenius on the square field places the trace image in its kernel. The
kernel has at most r elements by the root bound. Their cardinality product
is r squared, forcing equality of the two groups. The numerator and the
denominator of the recurrence are nonzero fixed elements at every good
base, and each nonzero trace fiber has r good elements.
-/
theorem split (s : ℕ) (positive : 0 < s) (size : Fintype.card K = (2^s)^2) :
    (good K s).card = Fintype.card K-2^s ∧ ∀ x∈good K s,
    (successors K s x).card = 2^s ∧ successors K s x ⊆ good K s := by
  let r := 2^s
  let T := trace K s
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have twice (x : K) : (x^r)^r=x := by rw [← pow_mul,← sq,← size]; exact FiniteField.pow_card x
  have fixed (x : K) : x∈T.ker ↔ x^r=x := by
    change x^r+x=0 ↔ _; rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  have incl : T.range ≤ T.ker := by
    rintro _ ⟨x,rfl⟩; apply (fixed _).mpr
    change (x^(2^s)+x)^(2^s)=x^r+x
    rw [add_pow_expChar_pow]; change (x^r)^r + x^r = x^r+x; rw [twice,add_comm]
  have cap : Fintype.card T.ker ≤ r := by
    let p : Polynomial K := Polynomial.X^r - Polynomial.X
    have deg : p.natDegree=r := by
      unfold p; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using large),Polynomial.natDegree_X_pow]
    have nz : p≠0 := by intro z; simp [z] at deg; omega
    let roots := (Finset.univ : Finset T.ker).image (fun x : T.ker => (x:K))
    have bound : roots.card ≤ p.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro x hx; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact (Polynomial.mem_roots nz).mpr (by simp [Polynomial.IsRoot,p,(fixed _).mp y.property])
    simpa only [roots,Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,deg] using bound
  have smaller : Fintype.card T.range ≤ Fintype.card T.ker :=
    Fintype.card_le_of_injective (fun x : T.range => (⟨x.1,incl x.2⟩ : T.ker)) (fun _ _ eq => Subtype.ext (congrArg (fun t : T.ker => (t:K)) eq))
  have product : Fintype.card T.ker * Fintype.card T.range = r^2 := by
    have eq := T.ker.card_mul_index
    rw [AddSubgroup.index_ker] at eq
    simpa only [Nat.card_eq_fintype_card,size] using eq
  have sizes : Fintype.card T.range = r ∧ Fintype.card T.ker=r := by
    have range : r ≤ Fintype.card T.range := by
      by_contra! lt
      have strict := Nat.mul_lt_mul_of_pos_left lt (show 0<r by omega)
      have bound := Nat.mul_le_mul_right (Fintype.card T.range) cap
      rw [← sq] at strict; omega
    omega
  have onto : T.range=T.ker := AddSubgroup.eq_of_le_of_card_ge incl (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,sizes.1,sizes.2])
  have zeroCard : (Finset.univ.filter (fun x : K => T x=0)).card=r := by
    rw [← sizes.2,← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp))
  constructor
  · have count := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun x : K => T x=0)
    rw [Finset.card_univ,zeroCard] at count
    have same : good K s = Finset.univ.filter (fun a : K => ¬T a=0) := by ext; simp [good,T]
    rw [same]; exact Nat.eq_sub_of_add_eq' count
  intro x hx
  have traceNZ : T x≠0 := (Finset.mem_filter.mp hx).2
  have xNZ : x≠0 := fun e => traceNZ (by rw [e,map_zero])
  have num : (x^(r+1))^r=x^(r+1) := by rw [pow_succ,mul_pow,twice,mul_comm]
  have denom : (T x)^r=T x := (fixed _).mp (incl ⟨x,rfl⟩)
  have image : rhs K s x∈T.range := by
    rw [onto,fixed]; change (x^(r+1)/T x)^r = x^(r+1)/T x; rw [div_pow,num,denom]
  have goodRhs : rhs K s x ≠ 0 := div_ne_zero (pow_ne_zero _ xNZ) traceNZ
  refine ⟨?_,fun y mem => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  · exact (AddMonoidHom.card_fiber_eq_of_mem_range T image (⟨0,map_zero T⟩ : 0∈Set.range T)).trans zeroCard
  · exact fun zero => goodRhs ((Finset.mem_filter.mp mem).2.symm.trans zero)

/--
---
conclusion: Lax641446.TowerPoints.count
---
Tuples with different tails are disjoint. At each extension every tail
ends at a good point and admits exactly r distinct good heads.
-/
theorem count (s : ℕ) (positive : 0 < s) (size : Fintype.card K = (2^s)^2) (n : ℕ) :
    (tuples K s n).card = (Fintype.card K-2^s)*(2^s)^n := by
  obtain ⟨base,splitAt⟩ := Lax641446.TowerPoints.split K s positive size
  have heads (n : ℕ) (xs : List K) (mem : xs∈tuples K s n) : xs.headD 0∈good K s := by
    induction n generalizing xs with
    | zero => obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem; exact hx
    | succ n ih =>
      obtain ⟨ys,hy,mem⟩ := Finset.mem_biUnion.mp mem
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
      exact (splitAt _ (ih ys hy)).2 hx
  induction n with
  | zero =>
    rw [tuples,Finset.card_image_of_injective _ (fun _ _ eq => List.cons.inj eq |>.1),base,pow_zero,mul_one]
  | succ n ih =>
    rw [tuples,Finset.card_biUnion]
    · have each (xs : List K) (hx : xs∈tuples K s n) :
          ((successors K s (xs.headD 0)).image (fun y => y::xs)).card=2^s := by
        rw [Finset.card_image_of_injective _ (fun _ _ eq => List.cons.inj eq |>.1)]
        exact (splitAt _ (heads n xs hx)).1
      simp only [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,ih,pow_succ]; ring
    · intro x _ y _ ne; apply Finset.disjoint_left.mpr
      intro z hx hy; obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,eq⟩ := Finset.mem_image.mp hy; exact ne (List.cons.inj eq).2.symm

end
end Lax641446Proofs.TowerPoints
