import Lax641446.RankWalk
import Lax641446Proofs.CayleySpectrum
import Lax641446Proofs.FiniteWeights
import Lax641446Proofs.MaskedWalk
import Mathlib.Tactic

namespace Lax641446Proofs.RankWalk
open Lax641446.RankWalk Lax641446.CayleySpectrum Lax641446.MaskedParity Lax641446.MaskedWalk
open Lax641446.FiniteWeights Lax641446.ExteriorSelection Lax641446.EntropyRounding
open Lax641446.FourCalibration Lax641446.PrefixLaws
open Lax641446Proofs.PrefixLaws Lax641446Proofs.FourCalibration
open scoped Classical BigOperators
noncomputable section

section Functionals
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V] [Module K V]

def dot {n : ℕ} (v : Vec K n) : Module.Dual K (Vec K n) :=
  ∑ i, v i • LinearMap.proj i

omit [Fintype K] in
theorem dot_apply {n : ℕ} (v x : Vec K n) : dot v x = ∑ i, v i*x i := by
  simp [dot,LinearMap.sum_apply]

omit [Fintype K] in
theorem dot_zero {n : ℕ} (v : Vec K n) : dot v=0 ↔ ∀ i, v i=0 := by
  constructor
  · intro zero i
    have h := DFunLike.congr_fun zero (Pi.single i 1)
    simpa [dot_apply,Pi.single_apply] using h
  · intro h; ext x; simp [dot_apply,h]

omit [Fintype K] in
theorem char_mean (ℓ : K →+ ZMod 2) (onto : ∃ a, ℓ a≠0) (L : Module.Dual K V) :
    (𝔼 x, character ℓ L x)=indicator (decide (L=0)) := by
  by_cases z : L=0
  · simp [z,character,sign,indicator]
  · obtain ⟨a,ha⟩ := onto
    obtain ⟨w,hw⟩ := LinearMap.surjective z a
    have trans (x : V) : character ℓ L (x+w) = -character ℓ L x := by
      simp only [character,map_add,hw,Lax641446Proofs.CayleySpectrum.sign_add,show sign (ℓ a)= -1 from if_neg ha,mul_neg_one]
    have swap := Fintype.expect_equiv (Equiv.addRight w) (fun x => character ℓ L (x+w)) (character ℓ L) (fun _ => rfl)
    simp only [trans,Finset.expect_neg_distrib] at swap
    simp [z,indicator]; linarith

theorem zero_fiber (L : Module.Dual K V) (nz : L≠0) :
    (𝔼 x, indicator (decide (L x=0)))=1/(Fintype.card K:ℝ) := by
  obtain ⟨w,hw⟩ := LinearMap.surjective nz 1
  let prob (x : V) := indicator (decide (L x=0))
  have shift (a : K) : (𝔼 x, prob (x+a • w))=𝔼 x, prob x :=
    Fintype.expect_equiv (Equiv.addRight (a • w)) _ _ (fun _ => rfl)
  have each (x : V) : (𝔼 a : K, prob (x+a • w))=1/(Fintype.card K:ℝ) := by
    have equal (a : K) : prob (x+a • w) = if a= -(L x) then 1 else 0 := by
      have iff : L x+a=0 ↔ a= -(L x) := by constructor <;> intro h <;> linear_combination h
      simp only [prob,indicator,map_add,map_smul,hw,smul_eq_mul,mul_one,decide_eq_true_eq,iff]
    simp only [equal,Fintype.expect_eq_sum_div_card]; simp
  calc
    _ = 𝔼 a : K, 𝔼 x, prob (x+a • w) := by simp only [shift,Fintype.expect_const]; rfl
    _ = 𝔼 x, 𝔼 a : K, prob (x+a • w) := Finset.expect_comm ..
    _ = _ := by simp only [each,Fintype.expect_const]

end Functionals

variable {b : ℕ} {P : Presentation b} {μ : ℝ} (R : Model P μ)

def blockValue (L : Module.Dual P.K P.space) (i k : Fin R.n) : Module.Dual P.K (span R.u) :=
  (L.comp R.label.toLinearMap).comp (insertBlock i k)

def entries (L : Module.Dual P.K P.space) (j : Fin R.m) (i k : Fin R.n) := blockValue R L i k (atom R.u j)

theorem single_sum {K U : Type} [Field K] [AddCommGroup U] [Module K U] {n : ℕ} (x : Fin n → Fin n → U) :
    ∑ i, ∑ k, insertBlock (K:=K) i k (x i k) = x := by
  have sumSingle {W : Type} [AddCommMonoid W] (f : Fin n → W) : (∑ k, Pi.single k (f k))=f := by
    funext i; rw [Finset.sum_apply]; exact Fintype.sum_pi_single i f
  have row (i) : ∑ k, insertBlock (K:=K) i k (x i k) = Pi.single i (x i) := by
    change (∑ k, LinearMap.single K (fun _ : Fin n => Fin n → U) i (Pi.single k (x i k))) = _
    rw [← map_sum,sumSingle]; rfl
  simp_rw [row]; exact sumSingle x

/--
---
conclusion: Lax641446.RankWalk.evaluated
---
Expand the matrix functional in the matrix units. Every term is a scalar
times the pointwise product of two evaluation rows. Counting the zeros by
the root multiplicities of the corresponding norm gives the pencil bound.
-/
theorem evaluated {K : Type} [Field K] {m d : ℕ} (L : Submodule K (Fin m → K))
    (u : Fin m → Vec K d) (rows : ∀ i, (fun j => u j i) ∈ L) (rate : ℝ)
    (norm : Lax641446.EvaluationPencil.NormControl L rate) : Pencil u rate := by
  intro Q nonzero
  let matrixUnit (i k : Fin d) : Mat K d := insertBlock (K:=K) i k (1:K)
  have expand (j : Fin m) : Q (outer (u j)) =
      ∑ i, ∑ k, Q (matrixUnit i k)*(u j i*u j k) := by
    rw [← single_sum (K:=K) (outer (u j)),map_sum]
    apply Finset.sum_congr rfl; intro i _; rw [map_sum]; apply Finset.sum_congr rfl; intro k _
    have unit : insertBlock (K:=K) i k (outer (u j) i k) = (outer (u j) i k) • matrixUnit i k := by
      simp only [matrixUnit,← map_smul,smul_eq_mul,mul_one]
    rw [unit,map_smul,smul_eq_mul]; exact mul_comm ..
  let g (j : Fin m) := Q (outer (u j))
  let row (i : Fin d) := fun j => u j i
  have eq : g = ∑ i, ∑ k, Q (matrixUnit i k) • (row i*row k) := by
    funext j; simp only [g,expand,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,row]
  have mem : g∈Lax641446.EvaluationPencil.squareSpace L := by
    rw [eq]
    apply Submodule.sum_mem; intro i _; apply Submodule.sum_mem; intro k _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨row i,rows i,row k,rows k,rfl⟩
  exact Lax641446.EvaluationPencil.zero_fraction L rate norm g mem
    (fun eq => nonzero.elim (fun j ne => ne (congrFun eq j)))

/--
---
conclusion: Lax641446.RankWalk.columns
---
Choose functions with an identity evaluation submatrix. Their columns
contain every standard vector and the product-space estimate controls
every quadratic evaluation on the whole list.
-/
theorem columns {K : Type} [Field K] {m : ℕ} (L : Submodule K (Fin m → K)) (d : ℕ)
    (room : d ≤ Module.finrank K L) (rate : ℝ) (norm : Lax641446.EvaluationPencil.NormControl L rate) :
    ∃ u : Fin m → Vec K d, (∀ i, (fun j => u j i) ∈ L) ∧ (∀ i, ∃ j, u j = Pi.single i 1) ∧ Pencil u rate := by
  obtain ⟨f,atPoint,values⟩ := Lax641446.EvaluationPencil.normalize L d room
  let u (j : Fin m) (i : Fin d) := (f i:Fin m → K) j
  exact ⟨u,fun i => (f i).property,fun i => ⟨atPoint i,funext fun k => by simp [u,values,Pi.single_apply]⟩,
    Lax641446.RankWalk.evaluated L u (fun i => (f i).property) rate norm⟩

theorem separating (L : Module.Dual P.K P.space) (nz : L≠0) :
    ∃ (i k : Fin R.n) (j : Fin R.m), entries R L j i k≠0 := by
  by_contra! all
  apply nz
  have kills (i k : Fin R.n) : blockValue R L i k=0 := by
    apply LinearMap.ext; intro x
    have range : span R.u ≤ LinearMap.ker ((Subspace.dualLift (span R.u)) (blockValue R L i k)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      have id := congrArg (fun f : Module.Dual P.K (span R.u) => f (atom R.u j))
        (Subspace.dualLift_rightInverse (span R.u) (blockValue R L i k))
      exact id.trans (all i k j)
    have id := congrArg (fun f : Module.Dual P.K (span R.u) => f x)
      (Subspace.dualLift_rightInverse (span R.u) (blockValue R L i k))
    exact id.symm.trans (range x.2)
  ext y
  obtain ⟨x,rfl⟩ := R.label.surjective y
  rw [← single_sum (K:=P.K) x,map_sum,map_sum]
  apply Finset.sum_eq_zero; intro i _; rw [map_sum,map_sum]; apply Finset.sum_eq_zero; intro k _
  exact DFunLike.congr_fun (kills i k) (x i k)

theorem pencil_bound (L : Module.Dual P.K P.space) (i k : Fin R.n) (nz : ∃ j, entries R L j i k≠0) :
    (𝔼 j, indicator (decide (entries R L j i k=0))) ≤ R.pencilRate := by
  obtain ⟨Q,hQ⟩ := Subspace.dualRestrict_surjective (W:=span R.u) (blockValue R L i k)
  have pt (j : Fin R.m) : Q (outer (R.u j))=entries R L j i k := DFunLike.congr_fun hQ (atom R.u j)
  have ok := Lax641446.RankWalk.evaluated R.evaluation R.u R.rows R.pencilRate R.norm Q (by simpa only [pt] using nz)
  simpa only [pt] using ok

theorem linear_value (L : Module.Dual P.K P.space) (j : Fin R.m) (c e : Vec P.K R.n) :
    L (R.label (rankOne R.u j c e))=dot (fun i => dot (entries R L j i) e) c := by
  let H := L.comp R.label.toLinearMap
  have cell (i k : Fin R.n) : H (insertBlock (K:=P.K) i k ((c i*e k) • atom R.u j)) =
      (c i*e k)*entries R L j i k := by
    rw [map_smul,map_smul]; rfl
  calc
    _ = ∑ i, ∑ k, (c i*e k)*entries R L j i k := by
      change H (rankOne R.u j c e)=_
      rw [← single_sum (K:=P.K) (rankOne R.u j c e),map_sum]; simp only [map_sum,rankOne,cell]
    _ = _ := by
      simp only [dot_apply,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

def atIndex (L : Module.Dual P.K P.space) (j : Fin R.m) :=
  𝔼 e, 𝔼 c, character R.bit L (R.label (rankOne R.u j c e))

theorem kernel_probability (L : Module.Dual P.K P.space) (j : Fin R.m) :
    atIndex R L j=𝔼 e, indicator (decide (dot (fun i => dot (entries R L j i) e)=0)) := by
  unfold atIndex; apply Finset.expect_congr rfl; intro e _
  have eq (c) : character R.bit L (R.label (rankOne R.u j c e)) =
      character R.bit (dot (fun i => dot (entries R L j i) e)) c := congrArg (fun x => sign (R.bit x)) (linear_value R L j c e)
  simp only [eq,char_mean R.bit R.nontrivial_bit]

theorem index_estimate (L : Module.Dual P.K P.space) (j : Fin R.m) (i k : Fin R.n) :
    atIndex R L j ≤ 1/(Fintype.card P.K:ℝ) + indicator (decide (entries R L j i k=0)) := by
  rw [kernel_probability]
  by_cases bad : entries R L j i k=0
  · have trivial := Finset.expect_le_expect (s:=Finset.univ) (fun (e : Vec P.K R.n) _ =>
      Lax641446Proofs.FiniteWeights.indicator_le_one (decide (dot (fun i => dot (entries R L j i) e)=0)))
    simp only [Fintype.expect_const] at trivial
    simp only [bad,decide_true,indicator,ite_true]
    exact trivial.trans (le_add_of_nonneg_left (by positivity))
  · have nz : dot (entries R L j i)≠0 := fun h => bad ((dot_zero _).mp h k)
    have each (e) : indicator (decide (dot (fun a => dot (entries R L j a) e)=0)) ≤
        indicator (decide (dot (entries R L j i) e=0)) := by
      by_cases z : dot (fun a => dot (entries R L j a) e)=0
      · simp [z,(dot_zero _).mp z i,indicator]
      · simpa only [z,decide_false,show indicator false=0 from rfl] using
          (Lax641446Proofs.FiniteWeights.indicator_nonneg (decide (dot (entries R L j i) e=0)))
    have h := Finset.expect_le_expect (s:=Finset.univ) (fun e _ => each e)
    rw [zero_fiber _ nz] at h
    simpa only [bad,decide_false,show indicator false=0 from rfl,add_zero] using h

theorem law_mean (f : P.space → ℝ) : mean P.directions f =
    𝔼 j, 𝔼 e, 𝔼 c, f (R.label (rankOne R.u j c e)) := by
  rw [R.directions,sampledLaw,mean_map,mean_joint]
  simp only [mean_joint,mean_uniform]

theorem eigen (L : Module.Dual P.K P.space) (nz : L≠0) : |mean P.directions (character R.bit L)| ≤ μ := by
  let := R.nonempty
  obtain ⟨i,k,j,nzj⟩ := separating R L nz
  rw [law_mean R]; change |𝔼 j, atIndex R L j| ≤ μ
  have pos (j) : 0 ≤ atIndex R L j := by
    rw [kernel_probability]; exact Finset.expect_nonneg fun e _ => Lax641446Proofs.FiniteWeights.indicator_nonneg _
  rw [abs_of_nonneg (Finset.expect_nonneg (fun j _ => pos j))]
  have h := Finset.expect_le_expect (s:=Finset.univ) (fun j _ => index_estimate R L j i k)
  rw [Finset.expect_add_distrib,Fintype.expect_const] at h
  linarith only [h,pencil_bound R L i k ⟨j,nzj⟩,R.spatial]

include R in
theorem scalar (a : P.Kˣ) (f : P.space → ℝ) :
    mean P.directions (fun h => f ((a:P.K) • h))=mean P.directions f := by
  rw [law_mean R,law_mean R]
  apply Finset.expect_congr rfl; intro j _; apply Finset.expect_congr rfl; intro e _
  let shift : Vec P.K R.n ≃ Vec P.K R.n := ⟨fun c => (a:P.K) • c,fun c => (↑a⁻¹:P.K) • c,
    fun c => by simp [smul_smul],fun c => by simp [smul_smul]⟩
  apply Fintype.expect_equiv shift
  intro c; apply congrArg f; rw [← map_smul]; apply congrArg R.label
  funext i k; simp [shift,rankOne,smul_smul,mul_assoc]

/--
---
conclusion: Lax641446.RankWalk.spatial
---
In each pencil direction the character is the sign of a bilinear form in the
two block vectors. Outside the zeros of one nontrivial quadratic evaluation,
the kernel of the second-vector map is contained in a hyperplane of mass
one over the field size. Averaging gives the desired nonconstant eigenvalue
bound. Rescaling the first block vector proves scalar invariance.
-/
theorem spatial {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Model P μ) : Bounds P μ := by
  have size : (2:ℝ) < Fintype.card P.Kˣ := by exact_mod_cast Lax641446Proofs.MaskSpectrum.large P.fourTimes
  have pos := (div_pos (by norm_num : (0:ℝ)<2) (sub_pos.mpr size)).le.trans R.mask
  exact ⟨pos,R.mask,scalar R,Lax641446.CayleySpectrum.covariance P.directions R.bit R.nontrivial_bit μ pos (eigen R)⟩

/--
---
conclusion: Lax641446.RankWalk.internal
---
Apply the spatial covariance bound to the indicator of the same set in both
coordinates. Its squared value is itself. Clearing the population denominator
gives the directed internal-edge estimate, with the atom at zero included.
-/
theorem internal {b : ℕ} (P : Presentation b) (μ : ℝ) (R : Model P μ) :
    Lax641446.LineSupport.InternalEdgeBound P.directions.weight μ := by
  intro s _
  let f (x : P.space) : ℝ := if x∈s then 1 else 0
  let d := Lax641446.LineSupport.density s
  let Q : ℝ := Fintype.card P.space
  have qpos : 0 < Q := by dsimp [Q]; positivity
  have av : (𝔼 x, f x)=d := by
    simp [f,d,Lax641446.LineSupport.density,Fintype.expect_eq_sum_div_card]
  have sq (x) : (f x)^2=f x := by by_cases h : x∈s <;> simp [f,h]
  have pt (x) : mean P.directions (fun h => f x*f (x+h)) =
      if x∈s then Lax641446.LineSupport.stepMass P.directions.weight s x else 0 := by
    by_cases hx : x∈s
    · simp only [f,hx,ite_true,one_mul,Lax641446.LineSupport.stepMass,mean]
      apply Finset.sum_congr rfl; intro h _; by_cases mem : x+h∈s <;> simp [mem]
    · simp [f,hx]
  have edges : Lax641446.MaskedWalk.spatial P f f =
      (∑ x ∈ s, Lax641446.LineSupport.stepMass P.directions.weight s x)/Q := by
    simp only [Lax641446.MaskedWalk.spatial,pt,Fintype.expect_eq_sum_div_card]
    simp [Q]
  have bounds := Lax641446.RankWalk.spatial P μ R
  have h := (abs_le.mp (bounds.space f f)).2
  simp only [Lax641446.MaskedWalk.variance,edges,sq,av] at h
  have le : (∑ x ∈ s, Lax641446.LineSupport.stepMass P.directions.weight s x)/Q ≤ d*(d+μ) := by
    nlinarith only [h,mul_nonneg bounds.nonnegative (sq_nonneg d)]
  have denom : d*Q=(s.card:ℝ) := div_mul_cancel₀ _ qpos.ne'
  have final := (div_le_iff₀ qpos).mp le
  calc
    _ ≤ d*(d+μ)*Q := final
    _ = (s.card:ℝ)*(d+μ) := by rw [← denom]; ring

end
end Lax641446Proofs.RankWalk
