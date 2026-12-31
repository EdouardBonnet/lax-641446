import Lax641446.PrimaryScoreCoordinates
import Lax641446Proofs.ScoreCapture

namespace Lax641446Proofs.PrimaryScoreCoordinates
open MeasureTheory Set Filter
open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights Lax641446.EntropyRounding
open Lax641446.PrimaryScoreLaw Lax641446.ScoreCapture Lax641446.ScoreMarginals Lax641446.ScoreNoiseSpectrum
open Lax641446.PrimaryScoreCoordinates Lax641446.ScoreErasureProduct
open Lax641446Proofs.PrimaryScoreLaw Lax641446Proofs.ScoreErasureProduct Lax641446Proofs.PrefixLaws
open scoped Classical
noncomputable section
variable {b M : ℕ} {h : Fin M → ℕ}

instance entry_probability (P : Law (Predicate b)) (c : Coord h) : IsProbabilityMeasure (entry P c) := by
  obtain ⟨i,d⟩ := c
  cases d
  · exact inferInstanceAs (IsProbabilityMeasure (pmf P).toMeasure)
  · exact amplitude_probability

private theorem cons_m {A : Type} [MeasurableSpace A] {n : ℕ} :
    Measurable (fun z : A × (Fin n → A) => Fin.cons (α := fun _ : Fin (n+1) => A) z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable (@Prod.fst A (Fin n → A)))
  · simp only [Fin.cons_succ]
    fun_prop

private theorem integral_cons {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    {n : ℕ} (F : (Fin (n+1) → A) → ℝ) (good : Regular F) :
    (∫ x, F x ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
      ∫ a, ∫ t, F (Fin.cons a t) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  calc
    _ = ∫ z : A × (Fin n → A), F (Fin.cons z.1 z.2) ∂μ.prod (Measure.pi (fun _ => μ)) := by
      have eq := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp' F
      simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
        Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq] using eq.symm
    _ = _ := integral_prod _ ((good.comp cons_m).integrable _)

private theorem predicate_average (P : Law (Predicate b)) (n : ℕ) (G : (Fin n → Predicate b) → ℝ) :
    (∫ r, G r ∂Measure.pi (fun _ => (pmf P).toMeasure)) = mean (prior P n) G := by
  induction n with
  | zero =>
    let a : Fin 0 → Predicate b := Fin.elim0
    have eq : G = fun _ => G a := funext fun i => congrArg G (Subsingleton.elim i a)
    rw [eq,integral_const,mean_const]
    simp
  | succ n ih =>
    let K := ∑ r, |G r|
    have good : Regular G := ⟨measurable_of_finite _,K,fun r =>
      Finset.single_le_sum (f := fun i => |G i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)⟩
    rw [integral_cons _ _ good]
    simp_rw [ih]
    rw [pmf_average]
    exact (mean_cons (fun _ : Fin (n+1) => P) G).symm

private theorem add_measurable (ss : List ℝ) (B : Score b) :
    Measurable (fun z : (Fin ss.length → Predicate b) × (Fin ss.length → ℝ) => addSlots ss z.1 z.2 B) := by
  apply measurable_pi_lambda
  intro w
  apply measurable_const.add
  apply Finset.measurable_fun_sum
  intro j _
  have m : Measurable (fun z : (Fin ss.length → Predicate b) × (Fin ss.length → ℝ) => indicator (z.1 j w)) :=
    (measurable_of_finite indicator).comp ((measurable_pi_apply w).comp ((measurable_pi_apply j).comp measurable_fst))
  exact (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)).mul m

theorem amplitudes (ss : List ℝ) (r : Fin ss.length → Predicate b) (F : Score b → ℝ) (good : Regular F)
    (B : Score b) : (∫ a, F (addSlots ss r a B) ∂Measure.pi (fun _ => amplitude)) = conditioned ss r F B := by
  induction ss generalizing B with
  | nil =>
    have eq (a : Fin 0 → ℝ) : addSlots [] r a B = B := by funext w; simp [addSlots]
    simp [eq,conditioned]
  | cons s ss ih =>
    have m : Measurable (fun a => addSlots (s::ss) r a B) := (add_measurable (s::ss) B).comp (measurable_const.prodMk measurable_id)
    have head := integral_cons (n := ss.length) amplitude (fun a => F (addSlots (s::ss) r a B)) (good.comp m)
    refine head.trans ?_
    have step (a : ℝ) (t : Fin ss.length → ℝ) :
        addSlots (s::ss) r (Fin.cons a t) B = addSlots ss (fun j => r j.succ) t (shift B s (r 0) a) := by
      funext w
      have tails (j : Fin ss.length) : (s::ss).get j.succ = ss.get j := by cases j; rfl
      simp only [addSlots,shift,List.length_cons,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,List.get_cons_zero,tails]
      ring
    simp only [step,ih,conditioned]

def pack {n : ℕ} (e : Slot h ≃ Fin n) (z : (Fin n → Predicate b) × (Fin n → ℝ)) : Sample b h
  | (i,false) => z.1 (e i)
  | (i,true) => z.2 (e i)

private theorem pack_m {n : ℕ} (e : Slot h ≃ Fin n) : Measurable (pack (b := b) e) := by
  apply measurable_pi_lambda
  rintro ⟨i,d⟩
  cases d
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem pack_law {n : ℕ} (P : Law (Predicate b)) (e : Slot h ≃ Fin n) :
    MeasurePreserving (pack e)
      ((Measure.pi (fun _ : Fin n => (pmf P).toMeasure)).prod (Measure.pi (fun _ : Fin n => amplitude)))
      (Measure.pi (entry P)) := by
  refine ⟨pack_m e,(Measure.pi_eq (fun E mE => ?_)).symm⟩
  let A (j : Fin n) : Set (Predicate b) := E (e.symm j,false)
  let D (j : Fin n) : Set ℝ := E (e.symm j,true)
  have eq : pack e ⁻¹' univ.pi E = (univ.pi A) ×ˢ (univ.pi D) := by
    ext z
    change pack e z ∈ univ.pi E ↔ z.1 ∈ univ.pi A ∧ z.2 ∈ univ.pi D
    simp only [mem_univ_pi]
    constructor
    · intro all
      constructor
      · intro j; simpa [pack,A] using all (e.symm j,false)
      · intro j; simpa [pack,D] using all (e.symm j,true)
    · rintro ⟨l,r⟩ ⟨i,d⟩
      obtain ⟨j,rfl⟩ := e.symm.surjective i
      cases d
      · simpa [pack,A] using l j
      · simpa [pack,D] using r j
  rw [Measure.map_apply (pack_m e) (MeasurableSet.univ_pi mE),eq,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,
    Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,entry,atom,Finset.prod_mul_distrib]
  simp only [A,D]
  let l (i : Slot h) := (pmf P).toMeasure (E (i,false))
  let r (i : Slot h) := amplitude (E (i,true))
  change (∏ j, l (e.symm j))*(∏ j, r (e.symm j)) = (∏ i, r i)*∏ i, l i
  rw [e.symm.prod_comp l,e.symm.prod_comp r]
  ac_rfl

theorem score_m (ss : List ℝ) (e : Slot h ≃ Fin ss.length) : Measurable (score (b := b) ss e) := by
  have mr : Measurable (fun v : Sample b h => fun j => v (e.symm j,false)) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have ma : Measurable (fun v : Sample b h => fun j => v (e.symm j,true)) :=
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  exact (add_measurable ss 0).comp (mr.prodMk ma)

private theorem unpacked {n : ℕ} (P : Law (Predicate b)) (e : Slot h ≃ Fin n) (G : Sample b h → ℝ)
    (good : Regular G) : (∫ v, G v ∂Measure.pi (entry P)) =
      ∫ r, ∫ a, G (pack e (r,a)) ∂Measure.pi (fun _ : Fin n => amplitude) ∂Measure.pi (fun _ : Fin n => (pmf P).toMeasure) := by
  have law := pack_law P e
  rw [← law.map_eq,integral_map law.measurable.aemeasurable good.1.aestronglyMeasurable]
  exact integral_prod _ ((good.comp law.measurable).integrable _)

/--
---
conclusion: Lax641446.PrimaryScoreCoordinates.demand_law
---
Split the product into all presentations and all amplitudes. Integrate
the amplitudes by induction on the list of slots and average over the
independent finite tuple of presentations to recover the demand law.
-/
theorem demand_law (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (F : Score b → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ x, |F x| ≤ C) :
    (∫ v, F (score ss e v) ∂Measure.pi (entry (h := h) P)) = ∫ Y, F Y ∂demand P ss := by
  have good : Regular F := ⟨mf,C,cap⟩
  rw [unpacked P e _ (good.comp (score_m ss e))]
  simp only [score,pack,Equiv.apply_symm_apply,amplitudes ss _ F good,predicate_average]
  simpa [mixed] using Lax641446.ScoreErasureProduct.law P ss F mf C cap 0

/--
---
conclusion: Lax641446.PrimaryScoreCoordinates.conditional
---
Splicing at the presentation coordinates preserves every given predicate
and refreshes every amplitude. Integrating the fresh amplitudes gives
the iterated conditional score average at that exact tuple.
-/
theorem conditional (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (F : Score b → ℝ) (mf : Measurable F) (C : ℝ) (cap : ∀ x, |F x| ≤ C) (v : Sample b h) :
    reveal (entry P) (presentations h) (fun x => F (score ss e x)) v =
      conditioned ss (fun j => v (e.symm j,false)) F 0 := by
  have good : Regular F := ⟨mf,C,cap⟩
  have m : Measurable (splice (presentations h) v) := (Lax641446Proofs.ScoreMarginals.measurable_splice (X := fun c : Coord h => Value b c.2)
    (presentations h)).comp (measurable_const.prodMk measurable_id)
  unfold reveal
  rw [unpacked P e _ ((good.comp (score_m ss e)).comp m)]
  simp [score,splice,presentations,pack,amplitudes ss _ F good]

/--
---
conclusion: Lax641446.PrimaryScoreCoordinates.amplitude_signal
---
Under the demand law the Boolean lookup has variance $m(1-m)$. The
erasure contraction bounds the energy of its presentation projection.
The whole-slot noise bound then yields the captured amplitude energy for
the actual score, with the stated constant.
-/
theorem amplitude_signal (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (H : Score b → Bool) (mH : Measurable H) (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ) :
    let m := ∫ Y, indicator (H Y) ∂demand P ss
    let ν := m*(1-m)
    let f := fun v => indicator (H (score ss e v))
    noise (entry P) (slotNumber h) ρ h0 h1 f ≤ ν/16 →
      (1/4:ℝ)^(k+2)*ν ≤ captured (entry P) f := by
  let F (y : Score b) := indicator (H y)
  let m := ∫ y, F y ∂demand P ss
  let f (v : Sample b h) := F (score ss e v)
  let μ := entry (h := h) P
  have good : Regular F := ⟨(measurable_of_finite indicator).comp mH,1, fun y => by
    cases hy : H y <;> simp [F,hy,Lax641446.FiniteWeights.indicator]⟩
  have cap (y) : |F y| ≤ 1 := by cases hy : H y <;> simp [F,hy,Lax641446.FiniteWeights.indicator]
  have reg : Regular f := good.comp (score_m ss e)
  have ident (y) : (F y)^2 = F y := by cases hy : H y <;> simp [F,hy,Lax641446.FiniteWeights.indicator]
  have law := Lax641446.PrimaryScoreCoordinates.demand_law P ss e F good.1 1 cap
  have sq : (∫ v, (f v)^2 ∂Measure.pi μ) = m := by simpa only [f,ident] using law
  have := (Lax641446.PrimaryScoreLaw.probability P ss).1
  have m0 : 0 ≤ m := integral_nonneg (fun y => by cases hy : H y <;> simp [F,hy,Lax641446.FiniteWeights.indicator])
  have m1 : m ≤ 1 := by
    have bound := norm_integral_le_of_norm_le_const (μ := demand P ss) (f := F)
      (C := 1) (Eventually.of_forall cap)
    calc
      m ≤ |m| := le_abs_self _
      _ ≤ 1 := by simpa [m] using bound
  let g (r : Fin ss.length → Predicate b) := conditioned ss r F 0
  have center : mean (prior P ss.length) g = m := by
    simpa [g,m,mixed] using Lax641446.ScoreErasureProduct.law P ss F good.1 1 cap 0
  have conditional_sq : (∫ v, (reveal μ (presentations h) f v)^2 ∂Measure.pi μ) =
      mean (prior P ss.length) (fun r => (g r)^2) := by
    have gr := (Lax641446Proofs.ScoreMarginals.regular_reveal μ (presentations h) reg).sq
    rw [unpacked P e _ gr]
    have point (r a) : reveal μ (presentations h) f (pack e (r,a)) = g r := by
      rw [Lax641446.PrimaryScoreCoordinates.conditional P ss e F good.1 1 cap]
      simp [pack,g]
    simp [point,predicate_average]
  change noise μ (slotNumber h) ρ h0 h1 f ≤ (m*(1-m))/16 → _
  intro noise_bound
  apply Lax641446.ScoreCapture.from_noise μ k room ρ h0 h1 large f reg.1 1 (fun v => cap (score ss e v))
    (m*(1-m)) (mul_nonneg m0 (sub_nonneg.mpr m1)) _ noise_bound
  rw [sq,conditional_sq]
  have er := Lax641446.ScoreErasureProduct.contraction P ss F good.1 1 cap 0
  simp only [zero_add,ident] at er
  change 2*(mean (prior P ss.length) (fun r => (g r)^2)-(mean (prior P ss.length) g)^2) ≤ m-m^2 at er
  rw [center] at er
  nlinarith only [er]

end
end Lax641446Proofs.PrimaryScoreCoordinates
