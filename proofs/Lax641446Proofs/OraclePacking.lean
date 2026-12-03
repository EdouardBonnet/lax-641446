import Lax641446.OraclePacking
import Mathlib.Tactic

namespace Lax641446Proofs.OraclePacking
open Lax641446.OraclePacking Lax641446.MinorSlack Lax641446.RankMinors Matrix
open scoped Classical BigOperators
noncomputable section
variable {I J S K : Type} [Field K]

private lemma generator (M N : Factor I) : (fun A : Mat I K => M.eval A*N.eval A) ∈ products I K :=
  Submodule.subset_span ⟨M,N,rfl⟩

theorem borderEval (M : Factor I) (a b : I) (A : Mat I K) :
    (M.append a b).eval A = (border (fun i j => A (M.row i) (M.col j))
      (fun i => A (M.row i) b) (fun j => A a (M.col j)) (A a b)).det := by
  apply congrArg Matrix.det
  ext i j; cases i <;> cases j <;> rfl

private lemma cap [DecidableEq S] (M : Factor I) (s k : S) (A : Mat (I ⊕ S) K) :
    let C := (M.map Sum.inl).append (Sum.inr s) (Sum.inr s)
    C.eval (A+selector k) - C.eval A = (if s=k then 1 else 0)*M.eval (base A) := by
  dsimp only
  rw [borderEval,borderEval]
  simp only [Factor.map,Function.comp_apply,Matrix.add_apply,selector,Sum.inl_ne_inr,
    Sum.inr.injEq,false_and,and_false,if_false,add_zero,and_self]
  exact Lax641446.RankMinors.corner _ _ _ _ _

private lemma oneField [DecidableEq S] (s : S) (f : Mat I K → K) (h : f ∈ products I K) :
    ∃ g ∈ products (I ⊕ S) K, ∀ k A, g (A+selector k)-g A=(if s=k then 1 else 0)*f (base A) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨M,N,rfl⟩ := hz
    let C := (M.map Sum.inl).append (Sum.inr s) (Sum.inr s)
    let D : Factor (I ⊕ S) := N.map Sum.inl
    refine ⟨_,generator C D,fun k A => ?_⟩
    have eq : D.eval (A+selector k) = D.eval A := by
      apply congrArg Matrix.det; ext i j
      change (A+selector k : Mat (I ⊕ S) K) (Sum.inl (N.row i)) (Sum.inl (N.col j)) = A (Sum.inl (N.row i)) (Sum.inl (N.col j))
      simp [selector]
    change C.eval (A+selector k)*D.eval (A+selector k)-C.eval A*D.eval A = _
    rw [eq,←sub_mul,cap]
    change _ = _ * (M.eval (base A)*D.eval A)
    ring
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨p,hp,ep⟩ := ih; obtain ⟨q,hq,eq⟩ := jh
    refine ⟨p+q,Submodule.add_mem _ hp hq,fun k A => ?_⟩
    simp only [Pi.add_apply,mul_add,←ep k A,←eq k A]; ring
  | smul c f _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨c • p,Submodule.smul_mem _ c hp,fun k A => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sub,ep]; ring

/--
---
conclusion: Lax641446.OraclePacking.pack
---
Append the designated selector to the first minor of each product. A
selector difference changes only that corner and extracts the unbordered
minor. Sum the resulting functions over all fields.
-/
theorem pack [Fintype S] [DecidableEq S] (f : S → Mat I K → K) (h : ∀ s, f s ∈ products I K) :
    ∃ P ∈ products (I ⊕ S) K, ∀ (s : S) A, P (A+selector s)-P A = f s (base A) := by
  choose g mem isolate using fun s => oneField s (f s) (h s)
  refine ⟨∑ s, g s,Submodule.sum_mem _ (fun s _ => mem s),fun s A => ?_⟩
  simp only [Finset.sum_apply,←Finset.sum_sub_distrib,isolate,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/--
---
conclusion: Lax641446.OraclePacking.lines
---
On a rank-one line each determinant factor has degree at most 1.
Multiplication adds the bounds, and taking linear combinations preserves
the resulting degree bound of 2.
-/
theorem lines (P : Mat I K → K) (h : P ∈ products I K) (A : Mat I K) (u v : I → K) :
    ∃ p : Polynomial K, p.natDegree ≤ 2 ∧ ∀ t : K, p.eval t = P (fun i j => A i j+t*u i*v j) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨M,N,rfl⟩ := hf
    have factor (M : Factor I) := Lax641446.RankMinors.affine
      (fun i j => A (M.row i) (M.col j)) (fun i => u (M.row i)) (fun j => v (M.col j))
    obtain ⟨p,hp,ep⟩ := factor M; obtain ⟨q,hq,eq⟩ := factor N
    exact ⟨p*q,Polynomial.natDegree_mul_le.trans (by omega),fun t => by rw [Polynomial.eval_mul,ep,eq]; rfl⟩
  | zero => exact ⟨0,by simp,fun _ => Polynomial.eval_zero⟩
  | add f g _ _ ih jh =>
    obtain ⟨p,hp,ep⟩ := ih; obtain ⟨q,hq,eq⟩ := jh
    exact ⟨p+q,(Polynomial.natDegree_add_le ..).trans (max_le hp hq),fun t => by rw [Polynomial.eval_add,ep,eq]; rfl⟩
  | smul c f _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨Polynomial.C c*p,(Polynomial.natDegree_C_mul_le ..).trans hp,fun t => by rw [Polynomial.eval_mul,Polynomial.eval_C,ep]; rfl⟩

end
end Lax641446Proofs.OraclePacking
