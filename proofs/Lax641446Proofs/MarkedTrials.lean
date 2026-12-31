import Lax641446.MarkedTrials
import Lax641446Proofs.PresentedForcing
import Lax641446Proofs.TruthSlots
import Lax641446Proofs.PrimitiveFamily
import Lax641446Proofs.ScoreMarking
import Lax641446Proofs.DeletedBackgrounds

namespace Lax641446Proofs.MarkedTrials
open MeasureTheory Filter Lax641446.PresentedTrials Lax641446.ScorePathMenu Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.FiniteWeights Lax641446.RoundedScores Lax641446.PrimaryScoreLaw
open Lax641446.EntropyRounding Lax641446.PrimitiveFamily Lax641446.ScoreMarking Lax641446.MarkedTrials Lax641446.PrefixLaws
open Lax641446Proofs.PrefixLaws
open scoped Classical ENNReal
noncomputable section
variable {b k J : ℕ} {M : Tests b}

/--
---
conclusion: Lax641446.MarkedTrials.rates
---
The primitive completeness witness attains every prescribed type
probability. Conditional on a pattern, the independent conjunction
has the product of those probabilities. For the iid mode, the single
mixed probability is raised to the full conjunction length.
-/
theorem rates (D : BitSystem b) (same : M.system=system D) (w : Assignment b) (good : Perfect D w) :
    ∀ v, mean (vertical M v) (fun r => indicator (r w)) = target M v := by
  intro v
  cases v with
  | none => simpa only [vertical,target,Tests.p,same,Lax641446.TruthSlots.repeated] using Lax641446Proofs.TruthSlots.truth_rate D (M.context+1) w good
  | some v =>
    have R := Classical.choice (Lax641446.PrimitiveFamily.build D)
    have calibrated : ∀ i, mean (M.system.law i) (fun r => indicator (r w)) = M.system.target i := by
      rw [same]
      exact R.evaluates w good
    rw [vertical,mean_map]
    change (∑ r : Fin (M.context+1) → Predicate b, (∏ i, (M.system.law (v i)).weight (r i))*indicator (conjunction r w)) = ∏ i, M.system.target (v i)
    simp_rw [Lax641446Proofs.TruthSlots.and_value,←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i (r : Predicate b) => (M.system.law (v i)).weight r*indicator (r w))]
    exact Finset.prod_congr rfl fun i _ => calibrated (v i)

private theorem bounded (p : Bool) : |indicator p| ≤ 1 := by cases p <;> simp [indicator]

private theorem primary_mean (P : Sampler M k) (w : Assignment b) :
    (∫ z, indicator (z.1.eval w) ∂((pmf P.primary).toMeasure.prod amplitude)) = mean (vertical M none) (fun r => indicator (r w)) := by
  rw [integral_fun_fst (fun z : Lax641446.ScoreCells.Program b k => indicator (z.eval w)),Lax641446Proofs.PrimaryScoreLaw.pmf_average,←P.primary_law,mean_map]
  simp

private theorem fresh_mean (P : Sampler M k) (v : Vertical M) (w : Assignment b) :
    (∫ z, indicator (z.1.1.eval w) ∂freshLaw P (.inl v)) = mean (vertical M v) (fun r => indicator (r w)) := by
  have eq := congrArg (fun Q => mean Q (fun rr => indicator (rr.1 w))) (P.fresh_law (.inl v))
  simp only [mean_map,draw] at eq
  rw [freshLaw,integral_fun_fst (fun z : Lax641446.ScoreCells.Program b k × Lax641446.ScoreCells.Program b k => indicator (z.1.eval w)),Lax641446Proofs.PrimaryScoreLaw.pmf_average]
  simpa [Lax641446.PrimitivePrograms.pairEval] using eq

theorem atTag_bounded (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (c : Option (Tag M J))
    (f : Fresh b k → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ z, if z.1=c then f z.2 else 0 ∂trialLaw P J α h0 h1) =
      (labels M J α h0 h1).weight c * ∫ y, f y ∂freshLaw P (chosen c) := by
  let G (z : Option (Tag M J) × Fresh b k) := if z.1=c then f z.2 else 0
  have mg : Measurable G := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (mf.comp measurable_snd) measurable_const
  have bd (z) : |G z| ≤ |C| := by
    by_cases h : z.1=c
    · simpa only [G,if_pos h] using (cap z.2).trans (le_abs_self C)
    · simp [G,h]
  have mk (d : Option (Tag M J)) : Measurable (fun y : Fresh b k => (d,y)) := measurable_const.prodMk measurable_id
  have prob (m : Mode M) : IsProbabilityMeasure (freshLaw P m) := by unfold freshLaw; infer_instance
  have int (d : Option (Tag M J)) : Integrable G ((freshLaw P (chosen d)).map (fun x => (d,x))) :=
    .of_bound mg.aestronglyMeasurable |C| (Eventually.of_forall bd)
  change (∫ z, G z ∂_) = _
  rw [trialLaw,integral_finsetSum_measure (fun d _ => (int d).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure,integral_map (mk _).aemeasurable mg.aestronglyMeasurable]
  rw [Finset.sum_eq_single c]
  · simp [G,ENNReal.toReal_ofReal ((labels M J α h0 h1).nonnegative c)]
  · intro d _ ne; simp [G,ne]
  · simp

theorem atTag (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (c : Option (Tag M J))
    (f : Fresh b k → ℝ) (mf : Measurable f) (cap : ∀ x, |f x| ≤ 1) :
    (∫ z, if z.1=c then f z.2 else 0 ∂trialLaw P J α h0 h1) =
      (labels M J α h0 h1).weight c * ∫ y, f y ∂freshLaw P (chosen c) :=
  atTag_bounded P J α h0 h1 c f mf 1 cap

theorem weight_tag (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (m : Mode M) (d : Fin J → Bool) :
    (labels M J α h0 h1).weight (some (m,d,true)) = beta M J α := by
  change α/(Fintype.card (Tag M J):ℝ) = _
  unfold beta
  congr 1
  simp [Tag,Mode,modes]
  ring

/--
---
conclusion: Lax641446.MarkedTrials.means
---
On a match only the chosen tag contributes. Its fresh predicate
keeps its original conjunction law, giving the joint hit probability.
For a shared hit the independent primary predicate contributes its
honest probability times the single shared-tag weight.
-/
theorem means (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (w : Assignment b) (honest : ∀ v, mean (vertical M v) (fun r => indicator (r w)) = target M v) :
    let ρ := sampleLaw P J α h0 h1
    (∀ m d, (∫ z, indicator (tagMatch m d z) ∂ρ) = beta M J α) ∧
    (∀ v d, (∫ z, indicator (verticalHit v d w z) ∂ρ) = beta M J α*target M v) ∧
    (∫ z, indicator (sharedHit w z) ∂ρ) = (1-α)*M.p := by
  let μ := (pmf P.primary).toMeasure.prod amplitude
  let ν := trialLaw P J α h0 h1
  have prob (m : Mode M) : IsProbabilityMeasure (freshLaw P m) := by unfold freshLaw; infer_instance
  have fresh (c : Option (Tag M J)) : (∫ z, if z.1=c then (1:ℝ) else 0 ∂ν) = (labels M J α h0 h1).weight c := by
    simpa using atTag P J α h0 h1 c (fun _ => 1) measurable_const (by simp)
  have probT : IsProbabilityMeasure ν := Lax641446Proofs.PresentedForcing.trialPr P J α h0 h1
  constructor
  · intro m d
    let c : Option (Tag M J) := some (m,d,true)
    let f (z : Option (Tag M J) × Fresh b k) := if z.1=c then (1:ℝ) else 0
    have eq (z : Sample M k J) : indicator (tagMatch m d z) = f z.2 := by simp [tagMatch,indicator,f,c]
    simp only [eq,sampleLaw]
    rw [integral_fun_snd f]
    simpa [ν,f] using (fresh c).trans (weight_tag M J α h0 h1 m d)
  constructor
  · intro v d
    let c : Option (Tag M J) := some (.inl v,d,true)
    let f (z : Fresh b k) := indicator (z.1.1.eval w)
    let g (z : Option (Tag M J) × Fresh b k) := if z.1=c then f z.2 else 0
    have eq (z : Sample M k J) : indicator (verticalHit v d w z)=g z.2 := by
      by_cases ht : z.2.1=c <;> simp [verticalHit,tagMatch,ht,g,c,indicator,f] at *
    have mf : Measurable f := (measurable_of_finite (fun z : Lax641446.ScoreCells.Program b k × Lax641446.ScoreCells.Program b k => indicator (z.1.eval w))).comp measurable_fst
    have id := atTag P J α h0 h1 c f mf (fun z => bounded _)
    change (∫ z, g z ∂ν) = _ * ∫ y, f y ∂freshLaw P (.inl v) at id
    simp only [eq,sampleLaw]
    rw [integral_fun_snd g]
    simpa [ν] using id.trans (by rw [weight_tag,fresh_mean,honest])
  · let f (z : Lax641446.ScoreCells.Program b k × ℝ) := indicator (z.1.eval w)
    let g (z : Option (Tag M J) × Fresh b k) := if z.1=none then (1:ℝ) else 0
    have eq (z : Sample M k J) : indicator (sharedHit w z)=f z.1*g z.2 := by
      cases ht : z.2.1 <;> simp [sharedHit,f,g,ht,indicator]
    simp only [eq,sampleLaw]
    rw [integral_prod_mul f g]
    change (∫ z, f z ∂μ)*(∫ z, g z ∂ν) = _
    rw [show (∫ z, f z ∂μ) = M.p from (primary_mean P w).trans (honest none),show (∫ z, g z ∂ν) = 1-α from fresh none,mul_comm]

private theorem event_m {n : ℕ} {Y : Type} [MeasurableSpace Y] (hit : Y → Bool) (mh : Measurable hit) (a : ℝ) :
    MeasurableSet (event (n := n) hit a) := measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ (fun i _ => ((measurable_of_finite indicator).comp mh).comp (measurable_pi_apply i)))

private theorem front_law {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] (n r : ℕ) :
    MeasurePreserving (front (Y := Y) n r) (Measure.pi (fun _ : Fin (n+r) => ρ)) (Measure.pi (fun _ : Fin n => ρ)) := by
  have join := Lax641446Proofs.DeletedBackgrounds.join (r := n) (n := r) ρ
  have mf : Measurable (front (Y := Y) n r) := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  refine ⟨mf,?_⟩
  change (Lax641446.DeletedBackgrounds.draws (n+r) ρ).map (front n r) = _
  rw [←join.map_eq,Measure.map_map mf join.measurable]
  have eq : (front (Y := Y) n r ∘ (fun z : (Fin n → Y) × (Fin r → Y) => fun i : Fin (n+r) =>
        Sum.elim z.1 z.2 (finSumFinEquiv.symm i))) = Prod.fst := by
    funext z i; simp [front,finSumFinEquiv_symm_apply_castAdd]
  rw [eq]
  exact (measurePreserving_fst (μ := Measure.pi (fun _ : Fin n => ρ)) (ν := Measure.pi (fun _ : Fin r => ρ))).map_eq

private theorem measurable_hits (M : Tests b) (k J : ℕ) (w : Assignment b) :
    (∀ (m : Mode M) (d : Fin J → Bool), Measurable (tagMatch (k := k) m d)) ∧
    (∀ (v : Vertical M) (d : Fin J → Bool), Measurable (verticalHit (k := k) v d w)) ∧
    Measurable (sharedHit (M := M) (k := k) (J := J) w) := by
  have tag_m (m : Mode M) (d : Fin J → Bool) : Measurable (tagMatch (k := k) m d) :=
    (measurable_of_finite (fun t : Option (Tag M J) => decide (t=some (m,d,true)))).comp (measurable_fst.comp measurable_snd)
  have primary_m : Measurable (fun z : Sample M k J => z.1.1.eval w) :=
    (measurable_of_finite (fun p : Lax641446.ScoreCells.Program b k => p.eval w)).comp (measurable_fst.comp measurable_fst)
  have path_m : Measurable (fun z : Sample M k J => z.2.2.1.1.eval w) :=
    (measurable_of_finite (fun p : Lax641446.ScoreCells.Program b k => p.eval w)).comp
      (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have both : Measurable (fun z : Bool × Bool => z.1 && z.2) := measurable_of_finite _
  refine ⟨tag_m,fun v d => both.comp ((tag_m (.inl v) d).prodMk path_m),?_⟩
  exact both.comp (((measurable_of_finite (fun t : Option (Tag M J) => t.isNone)).comp
    (measurable_fst.comp measurable_snd)).prodMk primary_m)

/--
---
conclusion: Lax641446.MarkedTrials.witness
---
Restrict the iid batch to its first tested slots. Apply the count tail
bound to each tag and each positive vertical hit rate. A zero vertical
rate makes its count vanish almost surely. Apply the shared-hit bound
to the whole batch and sum all descriptor events, using the smallest
positive honest hit rate to bound their denominators.
-/
theorem witness (P : Sampler M k) (D : BitSystem b) (same : M.system=system D) (w : Assignment b) (good : Perfect D w)
    (J n r : ℕ) (hn : 0 < n) (α least : ℝ) (h0 : 0 < α) (h1 : α ≤ 1)
    (hl : 0 < least) (hu : least ≤ 1) (floor : ∀ v, 0 < target M v → least ≤ target M v) :
    (Measure.pi (fun _ : Fin (n+r) => sampleLaw P J α h0.le h1)).real (marked M k J n r α w) ≤
      2*(modes M:ℝ)*2^J/(n*beta M J α*least)+1/((n+r:ℕ)*M.p) := by
  let ρ := sampleLaw P J α h0.le h1
  let μ := Measure.pi (fun _ : Fin (n+r) => ρ)
  let ν := Measure.pi (fun _ : Fin n => ρ)
  let β := beta M J α
  have pr : IsProbabilityMeasure ρ := (Lax641446.PresentedTrials.distribution P J α h0.le h1).1
  have pμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin (n+r) => ρ)))
  have pν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => ρ)))
  have ppos : 0 < M.p := pow_pos M.honest_pos _
  have modepos : 0 < modes M := by unfold modes; omega
  have bpos : 0 < β := by dsimp [β,beta]; positivity
  have hnr : 0 < n+r := by omega
  have m := measurable_hits M k J w
  have honest := Lax641446.MarkedTrials.rates D same w good
  have avg := Lax641446.MarkedTrials.means P J α h0.le h1 w honest
  have ff := front_law ρ n r
  let A (a : Family M J) := front n r ⁻¹' event (tagMatch (k := k) a.1 a.2) β
  let B (a : Family M J) : Set (Fin (n+r) → Sample M k J) := match a.1 with
    | .inl v => front n r ⁻¹' event (verticalHit v a.2 w) (β*target M v)
    | .inr _ => ∅
  have plain (a : Family M J) : μ.real (A a) ≤ 1/(n*β) := by
    rw [show μ.real (A a) = ν.real (event (tagMatch a.1 a.2) β) from ff.measureReal_preimage (event_m _ (m.1 _ _) _).nullMeasurableSet]
    exact Lax641446.ScoreMarking.tail _ _ (fun _ => m.1 _ _) hn β bpos (fun _ => (avg.1 _ _).le)
  have hits (a : Family M J) : μ.real (B a) ≤ 1/(n*β*least) := by
    obtain ⟨mode,d⟩ := a
    cases mode with
    | inr side => change μ.real ∅ ≤ _; simp; positivity
    | inl v =>
      change μ.real (front n r ⁻¹' event (verticalHit v d w) (β*target M v)) ≤ _
      rw [ff.measureReal_preimage (event_m _ (m.2.1 v d) _).nullMeasurableSet]
      have tnon : 0 ≤ target M v := (honest v) ▸ mean_nonneg _ (fun q => by cases q w <;> simp [indicator])
      by_cases pos : 0 < target M v
      · apply (Lax641446.ScoreMarking.tail (fun _ : Fin n => ρ) _ (fun _ => m.2.1 v d) hn (β*target M v) (mul_pos bpos pos) (fun _ => (avg.2.1 v d).le)).trans
        apply one_div_le_one_div_of_le (by positivity)
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (floor v pos) (by positivity)
      · have zero : target M v=0 := le_antisymm (le_of_not_gt pos) tnon
        have no := Lax641446.ScoreMarking.zero (fun _ : Fin n => ρ) (fun _ => verticalHit v d w) (fun _ => m.2.1 v d)
          (fun _ => by simpa [zero] using avg.2.1 v d)
        simp only [zero,mul_zero,event,measureReal_def,no,ENNReal.toReal_zero]; positivity
  have sh : μ.real (event (sharedHit w) M.p) ≤ 1/((n+r:ℕ)*M.p) :=
    Lax641446.ScoreMarking.tail (fun _ : Fin (n+r) => ρ) _ (fun _ => m.2.2) hnr M.p ppos (fun _ =>
      (avg.2.2).le.trans (mul_le_of_le_one_left ppos.le (by linarith)))
  let K := Fintype.card (Family M J)
  let e : Fin K ≃ Family M J := (Fintype.equivFin _).symm
  have samefrac : 2/((2*(n+r):ℕ)*M.p) = 1/((n+r:ℕ)*M.p) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    field_simp
  have sum := Lax641446.ScoreMarking.marked μ K n (2*(n+r)) β M.p least (A ∘ e) (B ∘ e) (event (sharedHit w) M.p)
    bpos hl hu (fun i => plain (e i)) (fun i => hits (e i)) (sh.trans_eq samefrac.symm)
  have card : K = modes M*2^J := by simp [K,Mode,modes]; omega
  have unionA : (⋃ i, (A ∘ e) i) = ⋃ a, A a := e.surjective.iUnion_comp A
  have unionB : (⋃ i, (B ∘ e) i) = ⋃ a, B a := e.surjective.iUnion_comp B
  rw [unionA,unionB,samefrac,card] at sum
  have sets : (⋃ a, A a) ∪ (⋃ a, B a) ∪ event (sharedHit w) M.p = Lax641446.MarkedTrials.marked M k J n r α w := by
    unfold Lax641446.MarkedTrials.marked
    congr 1
  rw [sets] at sum
  simpa only [μ,ρ,β,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc] using sum


open Lax641446.ScoreCells Lax641446.ScoreKeys

/--
---
conclusion: Lax641446.MarkedTrials.cell_event
---
At the label of an assignment, the primary answer block evaluates its
primary program. A matching vertical tag selects the first fresh program,
whose block gives the same predicate value as the assignment. The three
empirical tests therefore select exactly the same event.
-/
theorem cell_event {l : ℕ} (M : Tests b) (k n r : ℕ) (α : ℝ) (old : Names b l)
    (x : Fin (n+r) → Sample M k (2^l)) (w : Assignment b) :
    cell (refine old (fun i => questions (x i))) w ∈ marks M k n r α old x ↔ x ∈ marked M k (2^l) n r α w := by
  let z := cell (refine old (fun i => questions (x i))) w
  have read := (Lax641446.ScoreCells.refinement old (fun i => questions (x i)) w).2
  have primary (i : Fin (n+r)) : (x i).1.1.test (answers z i 0) = (x i).1.1.eval w := by
    rw [show answers z i 0 = _ from read i 0]
    rfl
  have vhit (v : Vertical M) (d : Fin (2^l) → Bool) (i : Fin (n+r)) :
      (tagMatch (.inl v) d (x i) && (x i).2.2.1.1.test (answers z i 1)) = verticalHit v d w (x i) := by
    by_cases h : (x i).2.1=some (.inl v,d,true)
    · rw [show answers z i 1 = _ from read i 1]
      simp [tagMatch,verticalHit,h,questions,entry,Program.eval]
    · simp [tagMatch,verticalHit,h]
  change z ∈ _ ↔ _
  simp only [marks,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [and_iff_right (show ∃ u, cell (refine old (fun i => questions (x i))) u = z from ⟨w,rfl⟩)]
  unfold cellMarked Lax641446.MarkedTrials.marked
  simp only [vhit,primary,Set.mem_union,Set.mem_iUnion,Set.mem_preimage]
  change (_ ∨ (∃ v d, front n r x ∈ event (verticalHit v d w) _) ∨ x ∈ event (sharedHit w) _) ↔ _
  constructor
  · rintro (h | ⟨v,d,h⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨(.inl v,d),h⟩)
    · exact Or.inr h
  · rintro ((h | ⟨⟨m,d⟩,h⟩) | h)
    · exact Or.inl h
    · cases m with
      | inl v => exact Or.inr (Or.inl ⟨v,d,h⟩)
      | inr a => exact False.elim h
    · exact Or.inr (Or.inr h)

/--
---
conclusion: Lax641446.MarkedTrials.funded
---
Evenness gives exactly half the slots in the active batch. Its tested
prefix fits by the stage schedule. Substitute the actual marked-label
event in the witness probability estimate and multiply by the specified
comparison weight to obtain the funded cost.
-/
theorem funded {l : ℕ} (P : Sampler M k) (D : BitSystem b) (same : M.system=system D)
    (w : Assignment b) (good : Perfect D w) (old : Names b l) (U : Lax641446.ScoreFunding.Parameters)
    (S : Lax641446.ScoreFunding.StageChoice) {Λ : ℝ} (paid : U.Funded (2^l) Λ S)
    (hm : U.modes=modes M) (hp : U.p=M.p) (hu : U.least ≤ 1)
    (floor : ∀ v, 0 < target M v → U.least ≤ target M v) :
    let r := S.slots/2-S.batch
    let rate : ℝ := S.replacement
    let ρ := sampleLaw P (2^l) rate (by dsimp [rate]; exact_mod_cast paid.rate_pos.le) (le_trans paid.rate_half (by norm_num))
    U.T/(U.marked (2^l) S) * (Measure.pi (fun _ : Fin (S.batch+r) => ρ)).real
      {x | cell (refine old (fun i => questions (x i))) w ∈ marks M k S.batch r rate old x} ≤ U.budget := by
  let r := S.slots/2-S.batch
  have half : S.slots = 2*(S.batch+r) := by
    obtain ⟨j,hj⟩ := paid.even
    have fits := paid.fits
    dsimp [r]; omega
  have h0 : (0:ℝ) < S.replacement := by exact_mod_cast paid.rate_pos
  have h1 : (S.replacement:ℝ) ≤ 1 := paid.rate_half.trans (by norm_num)
  have est := Lax641446.MarkedTrials.witness P D same w good (2^l) S.batch r paid.batch_pos S.replacement U.least h0 h1 U.least_pos hu floor
  have mass : {x | cell (refine old (fun i => questions (x i))) w ∈ marks M k S.batch r S.replacement old x} =
      Lax641446.MarkedTrials.marked M k (2^l) S.batch r S.replacement w := Set.ext fun x => Lax641446.MarkedTrials.cell_event M k S.batch r _ old x w
  have bm : 0 < beta M (2^l) S.replacement := by
    have pm : 0 < modes M := by unfold modes; omega
    unfold beta; positivity
  have match_eq : U.matchRate (2^l) S = beta M (2^l) S.replacement := by
    simp [Lax641446.ScoreFunding.Parameters.matchRate,Lax641446.ScoreFunding.Parameters.families,beta,hm]
  have pos : 0 < U.marked (2^l) S := lt_min U.p_pos (mul_pos U.delta_pos (match_eq ▸ bm))
  have two : 1 / ((S.batch+r:ℕ)*M.p) = 2 / ((S.slots:ℝ)*M.p) := by
    rw [half]
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    field_simp
  dsimp only
  rw [show S.slots/2-S.batch = r from rfl,mass]
  refine (mul_le_mul_of_nonneg_left est (div_pos U.T_pos pos).le).trans ?_
  rw [two]
  simpa only [Lax641446.ScoreFunding.Parameters.families,hm,hp,match_eq] using paid.mark_cost


open Lax641446.CellSmoothing

/--
---
conclusion: Lax641446.MarkedTrials.raw_bound
---
Sum the coordinatewise derivative estimate over the selected labels.
The estimate holds for any chosen set, including one that depends on
the sample.
-/
theorem raw_bound {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (A : Finset (Fin n)) (u : Vec n) (F : Vec n → ℝ)
    (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C) :
    ∑ i ∈ A, |gradient ξ F u i| ≤ markedRaw ξ A u F := by
  cases n with
  | zero => simp [markedRaw,Finset.eq_empty_of_isEmpty A]
  | succ n => exact Finset.sum_le_sum fun i _ => (Lax641446.CellSmoothing.coordinate ξ pos F mf C cap u i).2

private theorem raw_linear {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (A : Finset (Fin n)) (u : Vec n) (j : Fin n) (c : ℝ) :
    markedRaw ξ A u (fun v => c+v j) = if j ∈ A then 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => simp [markedRaw,Lax641446.CellSmoothing.truth ξ pos,Finset.sum_ite_eq']

theorem marked_m (M : Tests b) (k J n r : ℕ) (α : ℝ) (w : Assignment b) :
    MeasurableSet (Lax641446.MarkedTrials.marked M k J n r α w) := by
  have mh := measurable_hits M k J w
  have f : Measurable (front (Y := Sample M k J) n r) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  apply MeasurableSet.union _ (event_m _ mh.2.2 _)
  apply MeasurableSet.union
  · exact MeasurableSet.iUnion fun a => f (event_m _ (mh.1 a.1 a.2) _)
  · apply MeasurableSet.iUnion
    rintro ⟨m,d⟩
    cases m with
    | inl v => exact f (event_m _ (mh.2.1 v d) _)
    | inr a => exact MeasurableSet.empty

/--
---
conclusion: Lax641446.MarkedTrials.raw_witness
---
At the witness only its own label contributes to the raw comparison,
with mass exactly one. The background and all preceding shifts cancel
from the endpoint difference. Integrating the remaining indicator gives
the probability of the actual empirical marking event.
-/
theorem raw_witness {l : ℕ} (M : Tests b) (k n r : ℕ) (α ξ : ℝ) (pos : 0 < ξ) (old : Names b l)
    (w : Assignment b) (μ : Measure (Fin (n+r) → Sample M k (2^l)))
    (base : (Fin (n+r) → Sample M k (2^l)) → ℝ)
    (shift : (Fin (n+r) → Sample M k (2^l)) → Vec (2^(l+(n+r)*(3*k)))) :
    (∫ x, markedRaw ξ (marks M k n r α old x) (shift x)
      (fun v => base x+v (cell (refine old (fun i => questions (x i))) w)) ∂μ) =
        μ.real (Lax641446.MarkedTrials.marked M k (2^l) n r α w) := by
  simp only [raw_linear ξ pos,Lax641446.MarkedTrials.cell_event]
  change (∫ x, (Lax641446.MarkedTrials.marked M k (2^l) n r α w).indicator (fun _ => (1:ℝ)) x ∂μ) = _
  simp [integral_indicator (marked_m M k (2^l) n r α w)]

end
end Lax641446Proofs.MarkedTrials
