/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210BoundsLimitChart

/-! # The Fatou direction on a compact set of `R_s ∩ R*_s`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5285–5291, with Bamler II, Theorem 9.21 in atlas form.

* `continuousAt_nashIntegrand_of_smooth`: the limit integrand `f_∞` is continuous at every point
  of `R_s` in the smooth set (chartwise continuity and positivity of `K(x_∞; ·)`).
* `setLIntegral_le_of_rows`: if for large `k` the row integrals `∫ ψ(f_k) dν_k` are at most `β`,
  then `∫_G ψ(f_∞) dν ≤ β` for every compact `G ⊆ R_s ∩ R*_s` and continuous `ψ`. The glue is that
  of `box210IntrinsicGood_of_chartPiece`: finitely many atlas slice images cover `G`, disjoint
  compact pieces exhaust `G` up to mass `η` (`exists_disjoint_compact_pieces`), their stage images
  are eventually disjoint (`ConvergenceChart.eventually_disjoint_shiftedImages`), and
  `chartPiece_lintegral_le` applies on each piece.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **The limit integrand is continuous at regular smooth points.** -/
theorem continuousAt_nashIntegrand_of_smooth {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o))
    (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times)
    (y : L.flow.Slice ⟨_, hbase⟩) (hyR : y ∈ regularSlice L.flow ⟨_, hbase⟩)
    (hys : (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') :
    ContinuousAt (nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩) y := by
  obtain ⟨ns, -, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' strictMono_id
  obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ hys
    ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩
  have hts : t = (t' none : ℝ) - τ :=
    congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpt
  subst hts
  have hp : K.lim.slice ⟨_, htm⟩ p = y :=
    (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact hS.leftOpen none t ht
  have hacc : IsLeftAccumulationTime L.limit.times ((t' none : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  have hemb := K.lim.isOpenEmbedding_slice_of_leftAccumulation ⟨_, htm⟩ hacc
  have hsO : (t' none : ℝ) - τ ∈ K.lim.openTimes :=
    K.lim.mem_openTimes_of_mem_nhds (mem_interior_iff_mem_nhds.1 hti)
  have hlt : (t' none : ℝ) - τ < ((⟨t' none, x' none⟩ : L.flow.SpaceTime).time : ℝ) := by
    simp only
    linarith
  have hcont := (isChartDensityBefore_regularPartHeatKernel (hS.ordConnected_times none) hIl
    (⟨t' none, x' none⟩ : L.flow.SpaceTime) K.lim _ hsO hlt).1
  have hreg : K.lim.slice ⟨_, htm⟩ p ∈ regularSlice L.flow ⟨_, hbase⟩ := by
    rw [hp]
    exact hyR
  have hpos : 0 < L.flow.regularPartHeatKernel ⟨t' none, x' none⟩
      (K.lim.toSpaceTime (p, ⟨_, hsO.1⟩)) :=
    hS.regularPartHeatKernel_pos none hreg hlt
  have hcf : ContinuousAt
      (nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ ∘ K.lim.slice ⟨_, htm⟩) p :=
    ((hcont.continuousAt.log hpos.ne').neg.sub continuousAt_const)
  have := (hemb.continuousAt_iff).1 hcf
  rw [hp] at this
  exact this

/-- **The Fatou direction on a compact set of `R_s ∩ R*_s`.** See the module docstring. -/
theorem setLIntegral_le_of_rows (hVol : Box210ChartVolumeLowerStatement.{0, 0}) {n : ℕ}
    [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o))
    (hconv : L.C.PointConvergesWithin t' x' ∅)
    (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (β : ℝ≥0∞)
    (hrow : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
        ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      ∫⁻ y, ENNReal.ofReal (ψ (nashIntegrand (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
          n ⟨t' (some k), x' (some k)⟩ τ hk y))
        ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow
          ⟨t' (some k), x' (some k)⟩ τ hk ≤ β)
    (G : Set (L.flow.Slice ⟨_, hbase⟩)) (hGc : IsCompact G)
    (hGR : G ⊆ regularSlice L.flow ⟨_, hbase⟩)
    (hGs : ∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
      smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') :
    ∫⁻ y in G, ENNReal.ofReal (ψ (nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ y))
      ∂nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ ≤ β := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  have he' : (0 : ℝ) < e := he
  obtain ⟨ns, hns, hat⟩ := exists_atlas_point hS hS.ordConnected_times hIn
    hS.regularPartsCompatible' strictMono_id
  set ν := nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hν
  set f := nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ with hf
  have := nashBaseMeasure_isFiniteMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩
  have hIl : ∀ t ∈ L.limit.times, ∃ r ∈ L.limit.times, r < t := by
    intro t ht
    rw [L.times_eq] at ht ⊢
    exact hS.leftOpen none t ht
  have hacc : IsLeftAccumulationTime L.limit.times ((t' none : ℝ) - τ) :=
    isLeftAccumulationTime_of_leftOpen (hS.ordConnected_times none) hIl hbase
  -- each point of `G` is a member point at the interior time `s`
  have hpt : ∀ y : G, ∃ K : ConvergenceChart
      (fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (id ∘ ns)))
      (L.C.reindex (Option.map (id ∘ ns))) ∅,
      ∃ hsK : (t' none : ℝ) - τ ∈ interior K.lim.times, ∃ p : K.lim.Carrier,
        K.lim.slice ⟨_, interior_subset hsK⟩ p = y.1 := by
    rintro ⟨y, hy⟩
    obtain ⟨K, p, ⟨t, htm⟩, hpt, hti⟩ := hat _ (hGs y hy)
      ⟨t' none, L.limit.subset (t' none).2, by simp; linarith⟩
    have hts : t = (t' none : ℝ) - τ :=
      congrArg (fun z : L.flow.SpaceTime => (z.time : ℝ)) hpt
    subst hts
    exact ⟨K, hti, p, (K.lim.eq_slice_of_toSpaceTime_eq (t := ⟨_, htm⟩) hpt).2⟩
  choose K hsK p hp using hpt
  have hemb : ∀ i : G, IsOpenEmbedding ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) :=
    fun i => (K i).lim.isOpenEmbedding_slice_of_leftAccumulation _ hacc
  set O : G → Set (L.flow.Slice ⟨_, hbase⟩) :=
    fun i => range ((K i).lim.slice ⟨_, interior_subset (hsK i)⟩) with hO
  have hOo : ∀ i, IsOpen (O i) := fun i => (hemb i).isOpen_range
  -- `ψ ∘ f` is continuous, hence bounded, on `G`
  have hfc : ContinuousOn f G := fun y hy =>
    (continuousAt_nashIntegrand_of_smooth L hS hIn t' x' τ hτ hbase y (hGR hy)
      (hGs y hy)).continuousWithinAt
  obtain ⟨M, hM⟩ := hGc.exists_bound_of_continuousOn (hψ.comp_continuousOn hfc)
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hfM : ∀ y ∈ G, ψ (f y) ≤ M' := fun y hy => by
    have h := hM y hy
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- finitely many chart images cover `G`; disjoint compact pieces
  obtain ⟨F, hF⟩ := hGc.elim_finite_subcover O hOo
    (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, p ⟨y, hy⟩, hp _⟩)
  set m : ℝ := (F.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set ε' : ℝ := e / (2 * (m + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'm : m * ε' ≤ e / 2 := by
    have h1 : ε' * (2 * (m + 1)) = e := by rw [hε']; field_simp
    nlinarith
  set η : ℝ := e / (2 * (M' + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hMη : M' * η ≤ e / 2 := by
    have h1 : η * (2 * (M' + 1)) = e := by rw [hη]; field_simp
    nlinarith
  obtain ⟨g, hgc, hgG, hgd, hgμ⟩ := exists_disjoint_compact_pieces ν O hOo F G hGc hF
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη0)
  have hgm : ∀ i, MeasurableSet (g i) := fun i => (hgc i).isClosed.measurableSet
  set Q : ∀ i : G, Set (K i).lim.Carrier :=
    fun i => (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ ⁻¹' g i with hQ
  have hQc : ∀ i, IsCompact (Q i) := fun i =>
    (hemb i).isInducing.isCompact_preimage' (hgc i) (fun z hz => (hgG i hz).2)
  have hQim : ∀ i, (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ '' Q i = g i := fun i =>
    image_preimage_eq_of_subset (fun z hz => (hgG i hz).2)
  -- the stage points and the piece estimate on each piece
  set xs : ∀ k, (pairFamily L.toSmoothSeq Tinf L.limit (some (id (ns k)))).flow.SpaceTime :=
    fun k => ⟨t' (some (id (ns k))), x' (some (id (ns k)))⟩ with hxs
  have hconv' : (L.C.reindex (Option.map (id ∘ ns))).PointConvergesWithin
      (fun o => (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (id ∘ ns)))
        (⟨t' none, x' none⟩ : L.flow.SpaceTime) xs o).time)
      (fun o => (extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (id ∘ ns)))
        (⟨t' none, x' none⟩ : L.flow.SpaceTime) xs o).point) ∅ :=
    (pointConvergesWithin_congr (C := L.C.reindex (Option.map (id ∘ ns)))
      (X := fun o => (⟨t' (o.map (id ∘ ns)), x' (o.map (id ∘ ns))⟩ :
        (pairFamily L.toSmoothSeq Tinf L.limit (o.map (id ∘ ns))).flow.SpaceTime))
      (Y := extend (P := fun o => pairFamily L.toSmoothSeq Tinf L.limit (o.map (id ∘ ns)))
        (⟨t' none, x' none⟩ : L.flow.SpaceTime) xs)
      (by funext o; cases o <;> rfl) ∅).1 (hconv.comp_strictMono (strictMono_id.comp hns))
  have hS' := hS.comp_strictMono (strictMono_id.comp hns)
  have hch := fun i (_ : i ∈ F) =>
    chartPiece_lintegral_le hVol hS' (K i) n _ xs hconv' τ hτ (hsK i) (Q i) (hQc i) ψ hψ ε' hε'0
  have hev1 := (eventually_all_finset F).2 hch
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hT : Tendsto (fun k => (t' (some (id (ns k))) : ℝ) - τ) atTop
      (𝓝 ((t' none : ℝ) - τ)) :=
    (hTt.comp (strictMono_id.comp hns).tendsto_atTop).sub_const τ
  have hev2 : ∀ᶠ k in atTop, ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      ∀ (ha : (t' (some (id (ns k))) : ℝ) - τ ∈ ((K i).chart k).times)
        (hb : (t' (some (id (ns k))) : ℝ) - τ ∈ ((K j).chart k).times),
        Disjoint ((fun q => ((K i).chart k).toSpaceTime ((K i).toCarrier k q, ⟨_, ha⟩)) '' Q i)
          ((fun q => ((K j).chart k).toSpaceTime ((K j).toCarrier k q, ⟨_, hb⟩)) '' Q j) := by
    refine (eventually_all_finset F).2 fun i hi => (eventually_all_finset F).2 fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    refine (ConvergenceChart.eventually_disjoint_shiftedImages hS' (K i) (K j) (hsK i) (hsK j)
      hT (hQc i) (hQc j) ?_).mono fun _ h _ => h
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hab' : (K j).lim.slice ⟨_, interior_subset (hsK j)⟩ b =
        (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ a := by
      simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq,
        true_and] at hab
      exact hab
    have hb' : (K i).lim.slice ⟨_, interior_subset (hsK i)⟩ a ∈ g j := hab' ▸ hb
    exact Set.disjoint_left.mp (hgd hi hj hij) ha hb'
  have hev3 := hns.tendsto_atTop.eventually hrow
  have hev4 := hns.tendsto_atTop.eventually
    (eventually_sub_sq_mem_times hS (fun o => ⟨t' o, x' o⟩) hbase hTt hτ.le)
  obtain ⟨k, h1, h2, h3, h4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  have hk' : 0 < τ ∧ ((t' (some (id (ns k))) : ℝ) - τ ∈
      (pairFamily L.toSmoothSeq Tinf L.limit (some (id (ns k)))).times) := ⟨hτ, h4.1⟩
  choose hkc hmeas hbd using fun i (hi : i ∈ F) => h1 i hi hk'
  set νk := nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (id (ns k)))).flow
    ⟨t' (some (id (ns k))), x' (some (id (ns k)))⟩ τ hk' with hνk
  set fk := nashIntegrand (pairFamily L.toSmoothSeq Tinf L.limit (some (id (ns k)))).flow n
    ⟨t' (some (id (ns k))), x' (some (id (ns k)))⟩ τ hk' with hfk
  set E : G → Set ((pairFamily L.toSmoothSeq Tinf L.limit (some (id (ns k)))).flow.Slice
      ⟨_, hk'.2⟩) := fun i =>
    if h : (t' (some (id (ns k))) : ℝ) - τ ∈ ((K i).chart k).times then
      (fun q => ((K i).chart k).slice ⟨_, h⟩ ((K i).toCarrier k q)) '' Q i else ∅ with hEdef
  have hE : ∀ i (hi : i ∈ F),
      E i = (fun q => ((K i).chart k).slice ⟨_, hkc i hi⟩ ((K i).toCarrier k q)) '' Q i :=
    fun i hi => dite_eq_left (hkc i hi)
  have hEm : ∀ i ∈ F, MeasurableSet (E i) := fun i hi => by
    rw [hE i hi]
    exact hmeas i hi
  have hEd : (F : Set G).PairwiseDisjoint E := by
    intro i hi j hj hij
    simp only [Function.onFun]
    rw [hE i hi, hE j hj, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine Set.disjoint_left.mp (h2 i hi j hj hij (hkc i hi) (hkc j hj)) ⟨a, ha, rfl⟩
      ⟨b, hb, ?_⟩
    simp only [RegularChart.toSpaceTime]
    exact congrArg (fun y => (⟨_, y⟩ :
      (pairFamily L.toSmoothSeq Tinf L.limit (some (id (ns k)))).flow.SpaceTime)) hab
  set G' := ⋃ i ∈ F, g i with hG'
  have hG'm : MeasurableSet G' := Finset.measurableSet_biUnion F fun i _ => hgm i
  set φ : L.flow.Slice ⟨_, hbase⟩ → ℝ≥0∞ := fun y => ENNReal.ofReal (ψ (f y)) with hφ
  set φk := fun y => ENNReal.ofReal (ψ (fk y)) with hφk
  have hpieces : ∫⁻ y in G', φ y ∂ν ≤ β + ENNReal.ofReal (m * ε') := by
    rw [hG', lintegral_biUnion_finset hgd (fun i _ => hgm i)]
    calc ∑ i ∈ F, ∫⁻ y in g i, φ y ∂ν
        ≤ ∑ i ∈ F, (∫⁻ y in E i, φk y ∂νk + ENNReal.ofReal ε') :=
          Finset.sum_le_sum fun i hi => by
            have h := hbd i hi
            rw [hQim i] at h
            rw [hE i hi]
            exact h
      _ = ∫⁻ y in ⋃ i ∈ F, E i, φk y ∂νk + ENNReal.ofReal (m * ε') := by
          rw [Finset.sum_add_distrib, lintegral_biUnion_finset hEd hEm, Finset.sum_const,
            nsmul_eq_mul, hm, ENNReal.ofReal_mul hm0, ENNReal.ofReal_natCast]
      _ ≤ β + ENNReal.ofReal (m * ε') := by
          gcongr
          exact setLIntegral_le_lintegral _ _ |>.trans (h3 hk')
  have hrest : ∫⁻ y in G \ G', φ y ∂ν ≤ ENNReal.ofReal (M' * η) := by
    calc ∫⁻ y in G \ G', φ y ∂ν ≤ ∫⁻ _ in G \ G', ENNReal.ofReal M' ∂ν :=
          lintegral_mono_ae ((ae_restrict_iff' (hGc.isClosed.measurableSet.diff hG'm)).2
            (Eventually.of_forall fun y hy => ENNReal.ofReal_le_ofReal (hfM y hy.1)))
      _ = ENNReal.ofReal M' * ν (G \ G') := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M' * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal (M' * η) := (ENNReal.ofReal_mul hM'0).symm
  calc ∫⁻ y in G, φ y ∂ν ≤ ∫⁻ y in G' ∪ G \ G', φ y ∂ν :=
        lintegral_mono_set fun y hy => by
          by_cases h : y ∈ G'
          · exact Or.inl h
          · exact Or.inr ⟨hy, h⟩
    _ ≤ ∫⁻ y in G', φ y ∂ν + ∫⁻ y in G \ G', φ y ∂ν := lintegral_union_le _ _ _
    _ ≤ β + ENNReal.ofReal (m * ε') + ENNReal.ofReal (M' * η) := add_le_add hpieces hrest
    _ ≤ β + e := by
        have hp1 : 0 ≤ m * ε' := mul_nonneg hm0 hε'0.le
        have hp2 : 0 ≤ M' * η := mul_nonneg hM'0 hη0.le
        rw [add_assoc, ← ENNReal.ofReal_add hp1 hp2]
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end RicciFlow.Bamler.Structure
