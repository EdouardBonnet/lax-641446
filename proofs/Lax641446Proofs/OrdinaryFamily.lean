import Lax641446.OrdinaryFamily
import Lax641446Proofs.ExtraSampler
import Lax641446Proofs.ProgramReduction
import Lax641446Proofs.TowerTestFamily
import Lax641446Proofs.FormulaSchedule

namespace Lax641446Proofs.OrdinaryFamily
open Lax641446.FormulaSchedule Lax641446.ScoreWriters Lax641446.ProgramReduction
open Lax641446.GapReduction Lax641446.ComputedTests Lax641446.FormulaAddresses
open Lax641446.PrimitiveFamily Lax641446.TowerComputedPencil Lax641446.PencilPresentation
open Lax641446.MatrixQuestions Lax641446.TargetWriters Lax641446.DemandWriters
open Lax641446.TowerTestFamily Lax641446.NumberedTests
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

theorem bound [CharP K 2] (D : Data e s μ) :
    ∃ power : ℕ, ∀ F, bits (pencil D F)≤(2*(3*formulaSize F+1))^power := by
  obtain ⟨_,m,_,_,_,spec⟩ := Lax641446.TowerSpanWriters.parameters q s D.pos
  refine ⟨q*(q-2^s)*2^s*(101^2+1),fun F => ?_⟩
  have len : m (encodeFormula F)=(pencil D F).m :=
    (spec F).2.1.trans (TowerTupleWriters.cardinal e s D.pos D.size _).symm
  have pos : 0<(pencil D F).m := Nat.zero_lt_of_lt (Classical.choice (D.nonempty F)).isLt
  have card : Fintype.card K=q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  apply (Lax641446.TowerTestFamily.positions (pencil D F)).trans
  rw [card,pow_mul _ (q*(q-2^s)*2^s)]
  apply le_trans _ (Nat.pow_le_pow_left (spec F).2.2 _)
  rw [←pow_mul,len]
  exact Nat.pow_le_pow_right (card ▸ Fintype.card_pos (α:=K)) (by omega)

def ar (K : Type) [Field K] [Fintype K] : Fin (Fintype.card (Kind K)+1) → ℕ :=
  Fin.cases (Lax641446.LineSampler.slots K) (fun _ => Lax641446.ExtraSampler.slots K)

def limit (K : Type) [Field K] [Fintype K] :=
  let m := Fintype.card Kˣ
  max 8 (max ((m+1)*m) (22*m))

theorem arity (K : Type) [Field K] [Fintype K] :
    (∀ i, 0<ar K i) ∧ (∀ i, ar K i≤limit K) := by
  have h : Fintype.card K=Fintype.card Kˣ+1 := by
    rw [Fintype.card_units]
    have := Fintype.card_pos (α:=K)
    omega
  constructor
  · intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · exact Fintype.card_pos (α:=Fin (Fintype.card K) × Kˣ)
    · exact Fintype.card_pos (α:=Fin 22 × Kˣ)
  · intro i
    refine Fin.cases ?_ (fun _ => ?_) i
    · change Fintype.card (Fin (Fintype.card K) × Kˣ) ≤ _
      rw [Fintype.card_prod,Fintype.card_fin,h]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · change Fintype.card (Fin 22 × Kˣ) ≤ _
      rw [Fintype.card_prod,Fintype.card_fin]
      exact le_trans (le_max_right _ _) (le_max_right _ _)

def Works [CharP K 2] (D : Data e s μ) (P : ∀ i, Draws (ar K i))
    (F : Formula) {b : ℕ} (B : BitSystem b) :=
  Lax641446.LineWriters.layout B.questions = Lax641446.LineWriters.layout (present D []) ∧
  Fintype.card B.questions.Kˣ=Fintype.card Kˣ ∧
  ∃ h : B.count=Fintype.card (Kind K)+1, ∀ i, Sampled (P (i.cast h)) (encodeFormula F) (B.test i)

theorem samplers [CharP K 2] (D : Data e s μ) (small : μ≤1/10^6) :
    ∃ P : ∀ i, Draws (ar K i), ∀ F (h : Marginals F (pencil D F) D.times (labels D F)),
      Works D P F (Lax641446.NumberedTests.system F (pencil D F) D.times (labels D F) small D.bit D.nb h) := by
  obtain ⟨line,read⟩ := Lax641446.LineSampler.sampler D
  choose extra sampled using Lax641446.ExtraSampler.sampler D
  let ix := Fintype.equivFin (Kind K)
  let P : ∀ i, Draws (ar K i) :=
    Fin.cases (motive:=fun i => Draws (ar K i)) line (fun i => extra (ix.symm i))
  refine ⟨P,fun F _ => ⟨rfl,rfl,rfl,?_⟩⟩
  intro i
  exact Fin.cases (read F) (fun j => sampled (ix.symm j) F) i

theorem given [CharP K 2] (D : Data e s μ) (small : μ≤1/10^6) (large : 128≤Fintype.card Kˣ)
    (r : ℕ) (hr : 0<r) (mix : ℝ) (hm : μ≤mix) :
    ∃ (A : Calibration r) (E : Tests A mix), Nonempty (Ordinary E) := by
  obtain ⟨power,poly⟩ := bound D
  obtain ⟨P,read⟩ := samplers D small
  obtain ⟨_,_,_,_,_,_,lo,up⟩ := FormulaSchedule.signs r
  obtain ⟨C,all⟩ := ScoreTestParameters.preserving mix (lower r) (upper r) (clip r) lo up.le
    (B:=(Fintype.card Kˣ:ℝ)) (k:=Fintype.card (Kind K)) (power:=power) hm (Works D P) (by
      intro F
      obtain ⟨h,raw,yes,no⟩ := Lax641446.NumberedTests.correct F (pencil D F) D.times (labels D F)
        small large D.bit D.nb
      exact ⟨_,_,read F h,raw,poly F,rfl,rfl,rfl,fun _ => rfl,yes,no⟩)
  obtain ⟨A,rfl⟩ := FormulaSchedule.calibrate r hr C
  choose E spec using all
  obtain ⟨pos,fit⟩ := arity K
  refine ⟨A,E,⟨Lax641446.LineWriters.layout (present D []),_,ar K,rfl,P,limit K,
    le_max_left _ _,pos,fit,?_,fun F => (spec F).1.1,fun F => (spec F).1.2.2⟩⟩
  have h := (spec []).2
  dsimp only at h
  rw [(spec []).1.2.1] at h
  exact h

/--
---
conclusion: Lax641446.OrdinaryFamily.build
---
Fix the field first. Build the numbered formula tests and their
polynomial-time samplers on this field. The arities and mask count
are common, so the selection of repetition parameters preserves the
same tests and gives the required total query length. Calibrate the
funding schedule with these common parameters.
-/
theorem build (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (A : Calibration q) (E : Tests A mix), Nonempty (Ordinary E) := by
  let μ := min mix (1/10^6)
  have pos : 0<μ := lt_min hm (by norm_num)
  obtain ⟨s,hs,h⟩ := TowerTestFamily.inputs μ pos
  let K := Ground s
  let : Fintype K := Fintype.ofFinite K
  obtain ⟨rate,size,room,budget,spatial,mask,large,times,bit,nb⟩ := h
  obtain ⟨D⟩ := Lax641446.ComputedTests.build (Fintype.equivFin K).symm s hs size rate μ
    room budget spatial mask times bit nb
  exact given D (min_le_right _ _) large q hq mix (min_le_left _ _)

end
end Lax641446Proofs.OrdinaryFamily
