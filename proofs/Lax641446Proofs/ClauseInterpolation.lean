import Lax641446.ClauseInterpolation
import Mathlib.Tactic

namespace Lax641446Proofs.ClauseInterpolation
open Lax641446.MinorSlack Lax641446.ClauseInterpolation Lax641446.ClauseGates Lax641446.GapReduction
open scoped Classical BigOperators
noncomputable section
variable {I J K : Type} [Field K] [DecidableEq I] [Fintype I]

theorem extension (t : Finset I → K) : extend t ∈ simple I K ∧ ∀ s, extend t (diagonal s)=t s := by
  have mem (s : Finset I) : (principal s : Mat I K → K) ∈ simple I K := Submodule.subset_span ⟨s,rfl⟩
  refine ⟨?_,Classical.epsilon_spec (interpolate t)⟩
  have h := (simple I K).sum_mem (t:=Finset.univ) (fun s _ => (simple I K).smul_mem (coefficients t s) (mem s))
  convert h using 1; funext A; simp [extend,Finset.sum_apply]

omit [Fintype I] in
theorem principal_embed [DecidableEq J] (e : I ↪ J) (s : Finset I) (T : Mat J K) :
    principal s (T.submatrix e e) = principal (s.map e) T :=
  Matrix.det_submatrix_equiv_self (s.equivMap e) (fun (i j : s.map e) => T i j)

omit [Fintype I] in
theorem pull [DecidableEq J] (e : I ↪ J) (f : Mat I K → K) (hf : f ∈ simple I K) :
    (fun A : Mat J K => f (A.submatrix e e)) ∈ simple J K := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,rfl⟩ := hf
    have mem : (principal (s.map e) : Mat J K → K) ∈ simple J K := Submodule.subset_span ⟨s.map e,rfl⟩
    convert mem using 1; funext T; exact principal_embed e s T
  | zero => exact (simple J K).zero_mem
  | add f g _ _ ih jh => exact (simple J K).add_mem ih jh
  | smul c f _ ih => exact (simple J K).smul_mem c ih

private def pairs (I K : Type) [DecidableEq I] [Field K] : Submodule K (Mat I K → K) :=
  Submodule.span K (Set.range (fun p : Finset I × Finset I => fun T : Mat I K => principal p.1 T*principal p.2 T))

omit [Fintype I] in
private lemma product {f g : Mat I K → K} (hf : f ∈ simple I K) (hg : g ∈ simple I K) :
    (fun T => f T*g T) ∈ pairs I K := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨t,rfl⟩ := hg; exact Submodule.subset_span ⟨(s,t),rfl⟩
    | zero => convert (pairs I K).zero_mem using 1; funext T; change _*0=0; ring
    | add f g _ _ ih jh => convert (pairs I K).add_mem ih jh using 1; funext T; change _*(f T+g T)=_*f T+_*g T; ring
    | smul c f _ ih =>
      convert (pairs I K).smul_mem c ih using 1; funext T; change _*(c*f T)=c*(_*f T); ring
  | zero => convert (pairs I K).zero_mem using 1; funext T; change 0*_=0; ring
  | add f g _ _ ih jh => convert (pairs I K).add_mem ih jh using 1; funext T; change (f T+g T)*_=f T*_+g T*_; ring
  | smul c f _ ih =>
    convert (pairs I K).smul_mem c ih using 1; funext T; change (c*f T)*_=c*(f T*_); ring

omit [Fintype I] in
private lemma one : (fun _ : Mat I K => (1:K)) ∈ simple I K := by
  have pm : (principal (∅ : Finset I) : Mat I K → K) = fun _ => 1 := funext fun _ => Matrix.det_isEmpty
  rw [←pm]; exact Submodule.subset_span ⟨∅,rfl⟩

omit [Fintype I] in
private lemma simple_pairs {f : Mat I K → K} (hf : f ∈ simple I K) : f ∈ pairs I K := by
  simpa only [mul_one] using product hf one

omit [DecidableEq I] [Fintype I] in
private lemma pointSub (U : Submodule K (Mat I K → K)) {f g : Mat I K → K} (hf : f∈U) (hg : g∈U) :
    (fun A => f A-g A)∈U := U.sub_mem hf hg

private lemma zero_residual (F : Mat I K → K) (pair : F∈pairs I K) (zero : ∀ S, F (diagonal S)=0) :
    F ∈ residual I K := by
  obtain ⟨c,rep⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp pair
  have eq (A : Mat I K) : (∑ j : Finset I × Finset I, c j*principal j.1 A*principal j.2 A)=F A := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc] using congrFun rep A
  have h := Lax641446.MinorSlack.slack c Prod.fst Prod.snd (fun S => (eq _).trans (zero S))
  rwa [funext eq] at h

private lemma diag_block (S : Finset (Triple I)) (i : Fin 3) :
    matrixBlock (diagonal S : Mat (Triple I) K) i = diagonal (slots S i) := by
  ext j k
  by_cases e : j=k
  · subst k; simp [matrixBlock,diagonal,slots]
  · simp [matrixBlock,diagonal,Matrix.diagonal,e]

/--
---
conclusion: Lax641446.ClauseInterpolation.interpolateGates
---
Use the public clause occurrence table and extend each Boolean gate by
principal minors. Each discrepancy is a linear combination of products of
two principal minors. On Boolean diagonals its value is the corresponding
Boolean gate discrepancy, which vanishes for a satisfying assignment.
The product reduction then supplies a residual in every case.
-/
theorem interpolateGates (F : Formula) (address : ℕ → Finset I) (assignment : Finset I → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) :
    ∃ (X : Mat I K → K) (Y Z : Pattern → Mat (Triple I) K → K),
      X∈simple I K ∧ (∀ a, Y a∈simple (Triple I) K ∧ Z a∈simple (Triple I) K) ∧
      (∀ s : Finset I, X (diagonal s) = value (assignment s)) ∧
      ∀ e, discrepancy F address X Y Z e ∈ residual (Triple I) K := by
  obtain ⟨y,z,boolean,gates⟩ := Lax641446.ClauseGates.complete (K:=K) F address assignment sat
  let X := extend (fun t => value (K:=K) (assignment t))
  let Y (a : Pattern) := extend (fun S : Finset (Triple I) => y (slots S) a)
  let Z (a : Pattern) := extend (fun S : Finset (Triple I) => z (slots S) a)
  have xmem : X∈simple I K := (extension _).1
  have xs (S : Finset I) : X (diagonal S) = value (assignment S) := (extension _).2 S
  have xblock (i : Fin 3) : (fun T => X (matrixBlock T i))∈simple (Triple I) K :=
    pull (⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩ : I ↪ Triple I) X xmem
  have ym (a : Pattern) : Y a∈simple (Triple I) K := (extension _).1
  have zm (a : Pattern) : Z a∈simple (Triple I) K := (extension _).1
  have mm (a : Pattern) (i : Fin 3) : (fun T => matchValue (X (matrixBlock T i)) (a i))∈simple (Triple I) K := by
    cases a i <;> simp only [matchValue,Bool.false_eq_true,if_false,if_true]
    · exact pointSub (simple (Triple I) K) one (xblock i)
    · exact xblock i
  refine ⟨X,Y,Z,xmem,fun a => ⟨ym a,zm a⟩,xs,fun e => zero_residual _ ?_ ?_⟩
  · cases e with
    | boolean => exact pointSub (pairs (Triple I) K) (product (xblock 0) (xblock 0)) (simple_pairs (xblock 0))
    | first a => exact pointSub (pairs (Triple I) K) (simple_pairs (ym a)) (product (extension (fun S => publicValue (K:=K) F address (slots S) a)).1 (mm a 0))
    | second a => exact pointSub (pairs (Triple I) K) (simple_pairs (zm a)) (product (mm a 1) (mm a 2))
    | exclusion a => exact product (ym a) (zm a)
  · intro S
    have xv (i : Fin 3) : X (matrixBlock (diagonal S) i) = value (assignment (slots S i)) := by rw [diag_block,xs]
    have yv (a : Pattern) : Y a (diagonal S) = y (slots S) a := (extension _).2 S
    have zv (a : Pattern) : Z a (diagonal S) = z (slots S) a := (extension _).2 S
    have pv (a : Pattern) : publicTable (K:=K) F address a (diagonal S)=publicValue F address (slots S) a := (extension _).2 S
    cases e with
    | boolean => simpa only [discrepancy,xv,←sq] using boolean (slots S 0)
    | first a => simpa only [discrepancy,xv,yv,pv,sub_eq_zero] using (gates (slots S) a).1
    | second a => simpa only [discrepancy,xv,zv,sub_eq_zero] using (gates (slots S) a).2.1
    | exclusion a => simpa only [discrepancy,yv,zv] using (gates (slots S) a).2.2

end
end Lax641446Proofs.ClauseInterpolation
