import Lax641446.MatrixSoundness
import Lax641446Proofs.MatrixStability
import Lax641446Proofs.BankShifts
import Lax641446Proofs.ClauseInterpolation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixSoundness
open Lax641446.MatrixSoundness Lax641446.MatrixQuestions Lax641446.MatrixBankMaps Lax641446.MatrixStability
open Lax641446.MatrixVerifier Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.BlockLayout
open Lax641446.RankWalk Lax641446.GapReduction Lax641446.BankAffinity Lax641446.BankShifts Lax641446.ExteriorSelection
open Lax641446.ClauseGates Lax641446.MinorSlack Lax641446.RankMinors Lax641446.LineSupport
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] {d m : ℕ} (u : Fin m → Vec K d)
  (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d) (F : Formula) (address : ℕ → Finset (Fin d))
  (P : G u → K) (H : Finset (G u))

omit [Fintype K] in
private theorem lower {n m : ℕ} {f : G u → K} (hf : Along H n f) (le : n≤m) : Along H m f := by
  intro x h hh; obtain ⟨p,hp,eq⟩ := hf x h hh; exact ⟨p,hp.trans le,eq⟩

omit [Fintype K] in
private theorem const (n : ℕ) (c : K) : Along H n (fun _ => c) :=
  fun _ _ _ => ⟨Polynomial.C c,by simp,fun _ => Polynomial.eval_C⟩

omit [Fintype K] in
private theorem add {n : ℕ} {f g : G u → K} (hf : Along H n f) (hg : Along H n g) : Along H n (fun A => f A+g A) := by
  intro A h hh; obtain ⟨p,dp,ep⟩ := hf A h hh; obtain ⟨q,dq,eq⟩ := hg A h hh
  exact ⟨p+q,(Polynomial.natDegree_add_le ..).trans (max_le dp dq),fun t => by simp only [Polynomial.eval_add,ep,eq]⟩

omit [Fintype K] in
private theorem sub {n : ℕ} {f g : G u → K} (hf : Along H n f) (hg : Along H n g) : Along H n (fun A => f A-g A) := by
  intro A h hh; obtain ⟨p,dp,ep⟩ := hf A h hh; obtain ⟨q,dq,eq⟩ := hg A h hh
  exact ⟨p-q,(Polynomial.natDegree_sub_le ..).trans (max_le dp dq),fun t => by simp only [Polynomial.eval_sub,ep,eq]⟩

omit [Fintype K] in
private theorem publicLine (a : Pattern) (rank : ∀ h∈H, ∃ j c e, h=direction u j c e) :
    Along H 1 (fun A => publicTable F address a (flatten u (addressData u A))) := by
  let table := fun S => publicValue (K:=K) F address (slots S) a
  apply Lax641446Proofs.BankShifts.along_sum (f:=fun s A => coefficients table s*principal s (flatten u (addressData u A)))
  intro s A h hh
  obtain ⟨j,c,e,rfl⟩ := rank h hh
  let l (v : s) := c (addr v.val.1)*u j v.val.2
  let r (v : s) := e (addr v.val.1)*u j v.val.2
  obtain ⟨p,hp,ev⟩ := Lax641446.RankMinors.affine (fun i y : s => flatten u (addressData u A) i y) l r
  refine ⟨Polynomial.C (coefficients table s)*p,(Polynomial.natDegree_C_mul_le ..).trans hp,fun t => ?_⟩
  rw [Polynomial.eval_mul,Polynomial.eval_C,ev]
  apply congrArg (coefficients table s * ·); apply congrArg Matrix.det
  ext i y; simp [flatten,addressData,l,r,direction,atom,outer]; ring

omit [Fintype K] in
private theorem mainDegree (permuted : ∀ (i : Fin 3) (V : G u), Along H 2 (fun A => P (permute u i A+V)))
    (lines : Along H 2 P) (rank : ∀ h∈H, ∃ j c e, h=direction u j c e) (e : Equation) :
    Along H 4 (mainValue u std k F address P e) := by
  have x (i : Fin 3) : Along H 2 (fun A => fetch u std k P .assignment (permute u i A)) := by
    have base : Along H 2 (fun A => P (permute u i A)) := by simpa using permuted i 0
    exact sub u H (permuted i _) base
  have bit (a : Pattern) (i : Fin 3) : Along H 2 (fun A => matchValue (fetch u std k P .assignment (permute u i A)) (a i)) := by
    cases a i <;> simp only [matchValue,Bool.false_eq_true,if_false,if_true]
    · exact sub u H (const u H 2 1) (x i)
    · exact x i
  have fs (s : Name) : Along H 2 (fetch u std k P s) := Lax641446Proofs.BankAffinity.along_diff lines _
  cases e with
  | boolean => exact sub u H (Lax641446Proofs.BankShifts.along_mul (x 0) (x 0)) (lower u H (x 0) (by decide))
  | first a => exact sub u H (lower u H (fs _) (by decide)) (Lax641446Proofs.BankShifts.along_mul
      (lower u H (publicLine u F address H a rank) (by decide : 1≤2)) (bit a 0))
  | second a => exact sub u H (lower u H (fs _) (by decide)) (Lax641446Proofs.BankShifts.along_mul (bit a 1) (bit a 2))
  | exclusion a => exact Lax641446Proofs.BankShifts.along_mul (fs _) (fs _)

omit [Fintype K] in
private theorem slackDegree (lines : Along H 2 P)
    (aff : ∀ (e : Equation) s r, Required s r → AffineOn (LinearMap.range (insertion u r)) (fetch u std k P (.slack e s))) (e : Equation) :
    Along H 4 (slackValue u std k P e) := by
  let B (r : Bool) : Submodule K (G u) := LinearMap.range (insertion u r)
  let emb (r : Bool) := (insertion u r).rangeRestrict
  let basis (r : Bool) := Module.Basis.ofVectorSpace K (B r)
  let V (A : G u) := emb false (offBlocks u std (addressData u A))
  let W (A : G u) := emb true (diagonalBlocks u std (fun x => x-1) (addressData u A))
  let U (A : G u) := emb false (diagonalBlocks u std (fun x => x^2-x) (addressData u A))
  have cv i : Along H 1 (fun A => (basis false).repr (V A) i) :=
    (Lax641446.MatrixBankMaps.degrees u std H (((basis false).coord i).comp (emb false))).1
  have cw i : Along H 1 (fun A => (basis true).repr (W A) i) :=
    (Lax641446.MatrixBankMaps.degrees u std H (((basis true).coord i).comp (emb true))).2.1
  have cz i : Along H 2 (fun A => (basis false).repr (U A) i) :=
    (Lax641446.MatrixBankMaps.degrees u std H (((basis false).coord i).comp (emb false))).2.2
  let f (s : Fin 3) := fetch u std k P (.slack e s)
  have d (s : Fin 3) : Along H 2 (f s) := Lax641446Proofs.BankAffinity.along_diff lines _
  have first := Lax641446.BankShifts.single H (B false) (basis false) (f 0) V 2 1 (d 0) (aff e 0 false (Or.inl rfl)) cv
  have second := Lax641446.BankShifts.double H (B false) (B true) (basis false) (basis true) (f 1) V W 2 1 1 (d 1)
    (aff e 1 false (Or.inl rfl)) (aff e 1 true (Or.inr rfl)) cv cw
  have third := Lax641446.BankShifts.single H (B false) (basis false) (f 2) U 2 2 (d 2) (aff e 2 false (Or.inl rfl)) cz
  exact add u H (add u H (lower u H first (by decide : 1+2≤4)) second) third

/--
---
conclusion: Lax641446.MatrixSoundness.corrected
---
Exactify the assignment and bank tests first. Each complete discrepancy
then has degree at most 4 on the good directions. A nonzero discrepancy
would occupy at least the support-gap fraction of all bases, exceeding
its tested rejection probability. The exact decoder now applies.
-/
theorem corrected (D : Law (G u)) (H : Finset (G u)) (ρ μ τ : ℝ) (geo : Geometry (K:=K) D H ρ μ) (lines : Along H 2 P)
    (permuted : ∀ (i : Fin 3) (V : G u), Along H 2 (fun A => P (permute u i A+V)))
    (rank : ∀ h∈H, ∃ j c e, h=direction u j c e) (nn : 0≤τ) (margin : 4*τ<kappa K ρ μ)
    (small : Small u std k F address P τ) : Satisfiable F := by
  obtain ⟨inv,aff⟩ := Lax641446.MatrixStability.exactTests u std k F address P D H ρ μ τ geo lines nn margin small
  apply Lax641446.MatrixDecoding.decode u std k F address P ?_ inv
  intro e A
  let f := fun x => mainValue u std k F address P e x-slackValue u std k P e x
  have deg : Along H 4 f := sub u H (mainDegree u std k F address P H permuted lines rank e) (slackDegree u std k P H lines aff e)
  have up : density (support f) ≤ τ := by
    have h := small (.clause e)
    change (𝔼 _ : Parameters u (.clause e : Kind K), 𝔼 A : G u, Lax641446.FiniteWeights.indicator (decide (f A≠0))) ≤ τ at h
    simpa only [Fintype.expect_const,Lax641446Proofs.MatrixStability.density_eq] using h
  by_contra failure
  have nz : f≠0 := fun z => failure (sub_eq_zero.mp (congrFun z A))
  have lo := Lax641446Proofs.BankAffinity.gap geo deg (by decide) nz
  linarith

end
end Lax641446Proofs.MatrixSoundness
