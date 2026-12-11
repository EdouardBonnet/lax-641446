import Lax641446.TowerFiniteWindow
import Mathlib.Tactic

namespace Lax641446Proofs.TowerFiniteWindow
open Module Polynomial Lax641446.TowerLocalBasis Lax641446.TowerField Lax641446.TowerJets
open Lax641446.TowerIntegral Lax641446.TowerCodimension Lax641446.TowerAmbient Lax641446.TowerGlobalSpace
open Lax641446.TowerMonomialBounds Lax641446.TowerAlgorithmBounds
open scoped Classical BigOperators TensorProduct
noncomputable section
variable {K : Type} [Field K]

private theorem exponent_le_shift (r n : ℕ) (hr : 1≤r) : exponent r n≤monomialShift r n (r^n) := by
  cases n with
  | zero => simp [exponent]
  | succ n =>
    let N := r^(n+1)
    have rN : r≤N := by
      simpa only [pow_one] using Nat.pow_le_pow_right hr (by omega : 1≤n+1)
    change (n+1)*r*r^(n+1+1)≤(n+1+2)*r*N^2
    rw [pow_succ r (n+1)]
    change (n+1)*r*(N*r)≤(n+1+2)*r*N^2
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right r (by omega)) (Nat.mul_le_mul_left N rN)

private theorem local_data [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) (u : Option K)
    (bad : ∀ a, u=some a → a^(2^s)=a) :
    let N := (2^s)^n
    ∃ δ≤N, ∀ h≥(N-1)*exponent (2^s) n, ∃ f : LatticeMap K N, Function.Injective f ∧ f.det.order.toNat=N*h+δ ∧
      ∀ (A : Finset K) (H d : ℕ) (P : Numerators N A H) (w : Fin N → PowerSeries K),
        (∀ i,incl K (w i)=(incl K PowerSeries.X)^(h+d)*place K u (coordinates N A H P i)) →
        (w∈LinearMap.range f ↔ regularAt L u d (fieldValue L A H P)) := by
  let N := (2^s)^n
  let := (place K u).toAlgebra
  let b := (L.basis.baseChange (LaurentSeries K)).reindex (numbering (2^s) n)
  obtain ⟨c,δ,integral,bound,nz,order⟩ := Lax641446.TowerLocalBasis.exceptional s positive n L liftable u bad
  let B := exponent (2^s) n
  have monom := Lax641446.TowerMonomialBounds.exceptional s positive n L liftable u bad
  have sandwich := Lax641446.TowerCoordinateBounds.exceptional s positive n L liftable u bad B monom
  refine ⟨δ,bound,fun h hh => ?_⟩
  have entries (i j : Fin N) : (incl K PowerSeries.X)^h*(b.toMatrix c) i j ∈ Set.range (incl K) := by
    have cj : regular (K:=K) (c j) := by
      apply (integral _).mpr
      intro k
      by_cases eq : j=k
      · subst k; exact ⟨1,by simp⟩
      · exact ⟨0,by simp [eq]⟩
    obtain ⟨P,hP⟩ := sandwich.2 (c j) cj i
    refine ⟨PowerSeries.X^(h-(N-1)*B)*P,?_⟩
    rw [map_mul,map_pow,hP,←mul_assoc,←pow_add,Nat.sub_add_cancel hh]
    rfl
  obtain ⟨f,inj,ord,test⟩ := Lax641446.TowerScaledBasis.at_exponent N δ h b c integral nz order entries
  refine ⟨f,inj,ord,fun A H d P w hw => test (localValue L u d (fieldValue L A H P)) w (fun i => ?_)⟩
  rw [hw,pow_add,mul_assoc]
  congr 1
  exact (Lax641446.TowerJets.coefficients L A H P u d i).symm

/--
---
conclusion: Lax641446.TowerFiniteWindow.dimension
---
At every exceptional place the scaled transition matrix is integral by
the monomial denominator and cofactor bounds. The displayed window
clears every such matrix, including the base-parameter shift at infinity.
The simultaneous local kernel has dimension at least the tower degree.
-/
theorem dimension [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (n : ℕ)
    (L : Level K (2^s) n) (liftable : AllowsEvaluation L) :
    let r := 2^s
    let N := r^n
    let A := fixed K r
    ∀ H≥Lax641446.TowerAlgorithmBounds.window r n N, ∃ W : Submodule K (Numerators N A H), N≤Module.finrank K W ∧
      ∀ P, P∈W ↔ allowed L (r+1) (fieldValue L A H P) := by
  let r := 2^s
  let N := r^n
  let D := r+1
  let A := fixed K r
  have ⟨card,atFixed⟩ := Lax641446.TowerGlobalSpace.fixed_points (K:=K) s positive
  let enum : Fin r ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans card)).symm
  let u : Fin (r+1) → Option K := Fin.lastCases none (fun j => some (enum j:K))
  have valid (i : Fin (r+1)) : ∀ a, u i=some a → a∈A := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [u]
    · intro a h; have eq : (enum j:K)=a := Option.some.inj (by simpa only [u,Fin.lastCases_castSucc] using h)
      exact eq ▸ (enum j).property
  have data (i : Fin (r+1)) := local_data s positive n L liftable (u i) (fun a h => (atFixed a).mp (valid i a h))
  choose δ bound scaled using data
  let M := (N-1)*exponent r n
  have fit : M+D≤window r n N := by
    have lhs : N-1≤2*N-1 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul lhs (exponent_le_shift r n (by
      exact Nat.one_le_pow s 2 (by decide)))) D
  change ∀ H≥window r n N,_
  intro H room
  have size := fit.trans room
  let h (i : Fin (r+1)) := if i=Fin.last r then H-D else H
  let d (i : Fin (r+1)) := if i=Fin.last r then D else 0
  have clear (i) : M≤h i := by
    dsimp only [h]; split <;> omega
  have plus (i) : h i+d i=H := by dsimp only [h,d]; split <;> omega
  choose f inj ord criterion using fun i => scaled i (h i) (clear i)
  choose j jets using fun i => Lax641446.TowerJets.jets N A H (u i) (valid i)
  have membership (P : Numerators N A H) :
      P∈permitted f j ↔ ∀ i,regularAt L (u i) (d i) (fieldValue L A H P) := by
    simp only [permitted,Submodule.mem_iInf,Submodule.mem_comap,Submodule.restrictScalars_mem]
    apply forall_congr'
    intro i
    exact criterion i A H (d i) P (j i P) (by rw [plus]; exact jets i P)
  have amb : Module.finrank K (Numerators N A H)=N*(1+(r+1)*H) := by
    rw [Module.finrank_pi_fintype]
    simp [(degreeLTEquiv K ((A.card+1)*H+1)).finrank_eq,show A.card=r from card,Nat.add_comm 1]
  refine ⟨permitted f j,Lax641446.TowerCodimension.dimension N r H (by omega) amb f inj j δ bound ord,?_⟩
  intro P
  rw [membership]
  constructor
  · intro ok
    constructor
    · intro a
      by_cases ha : a∈A
      · obtain ⟨i,hi⟩ := enum.surjective ⟨a,ha⟩
        have eq : (enum i:K)=a := congrArg Subtype.val hi
        simpa [u,d,Fin.castSucc_ne_last,eq] using ok i.castSucc
      · have outside : a^r+a≠0 := by intro eq; apply ha; apply (atFixed a).mpr; exact (add_eq_zero_iff_eq_neg.mp eq).trans (CharTwo.neg_eq a)
        exact Lax641446.TowerJets.ordinary s positive n L liftable A H P a outside ha
    · simpa [u,d,D] using ok (Fin.last r)
  · rintro ⟨hf,hi⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [u,d,D] using hi
    · simpa [u,d,Fin.castSucc_ne_last] using hf (enum j)

end
end Lax641446Proofs.TowerFiniteWindow
