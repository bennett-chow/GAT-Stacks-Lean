/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalConvergenceChartSpatialRadius
/-! # Local regularity of the actual original-radius chart limit
The same continuous radius has a finite positive coordinate neighborhood on which
its real representative is Lipschitz. At an infinite value it is locally constant
in the actual product topology. Both conclusions use the actual source limits.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u v
namespace Bamler.SmoothFlow
open MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

private theorem real_sub_bound {a b e : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (he : e ≠ ⊤) (hab : a ≤ b + e) (hba : b ≤ a + e) :
    |a.toReal - b.toReal| ≤ e.toReal := by
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, he⟩) hab
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, he⟩) hba
  rw [ENNReal.toReal_add hb he] at h₁
  rw [ENNReal.toReal_add ha he] at h₂
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem sub_bound_of_sq_bound {a b η C d : ℝ} (hη : 0 < η)
    (ha : η ≤ a) (hb : η ≤ b) (hsq : |a ^ 2 - b ^ 2| ≤ C * d) :
    |a - b| ≤ (C / η) * d := by
  have hab : 0 ≤ a + b := by linarith
  have hfactor : |a - b| * (a + b) = |a ^ 2 - b ^ 2| := by
    rw [← abs_of_nonneg hab, ← abs_mul]
    congr 1
    ring
  have hbound : |a - b| * η ≤ C * d :=
    (mul_le_mul_of_nonneg_left (by linarith : η ≤ a + b) (abs_nonneg _)).trans
      (hfactor.le.trans hsq)
  have hdiv := (le_div_iff₀ hη).mpr hbound
  convert hdiv using 1
  ring

/-- Actual source convergence gives local constancy at infinity and a genuine
finite positive coordinate neighborhood with a Lipschitz real representative. -/
theorem original_convergence_chart_radius_limit_locallyLipschitz
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (Q : ConvergenceChart P C J) (N : ℕ)
      (hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes),
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        ∀ g : C(↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier, ℝ≥0∞),
          (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) →
          ∀ (t₀ : ↥(interior Q.lim.times ∩ Iio T)) (p : Q.lim.Carrier),
            (g (t₀, p) = ⊤ → ∀ᶠ z in 𝓝 (t₀, p), g z = ⊤) ∧
            (0 < g (t₀, p) → g (t₀, p) ≠ ⊤ →
              let χ := extChartAt (𝓡 Q.lim.dim) p
              let G : (↥(interior Q.lim.times ∩ Iio T) ×
                EuclideanSpace ℝ (Fin Q.lim.dim)) → ℝ≥0∞ :=
                  fun z => g (z.1, χ.symm z.2)
              ∃ L : ℝ≥0, ∃ V : Set (↥(interior Q.lim.times ∩ Iio T) ×
                EuclideanSpace ℝ (Fin Q.lim.dim)),
                V ∈ 𝓝 (t₀, χ p) ∧ V ⊆ univ ×ˢ χ.target ∧
                  (∀ z ∈ V, 0 < G z ∧ G z ≠ ⊤) ∧
                  LipschitzOnWith L (fun z => (G z).toReal) V) := by
  classical
  intro sources domains P A J C Q N hadm F g hg t₀ p
  have htime := original_convergence_chart_radius_limit_sq_time S hi hleft hreg hf hK hT
    pole Pinf C Q N hadm g hg
  obtain ⟨U, hU, hp, hUsource, L, hL, δ, hδ, hw, hspace⟩ :=
    (original_convergence_chart_radius_limit_spatial S hi hf hK hT pole Pinf C Q
      N hadm g hg).2 t₀ p
  have ht₀ : (t₀ : ℝ) ∈ Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) :=
    ⟨by linarith, by linarith⟩
  constructor
  · intro htop
    filter_upwards [prod_mem_nhds (univ_mem : (univ : Set
      ↥(interior Q.lim.times ∩ Iio T)) ∈ 𝓝 t₀) (hU.mem_nhds hp)] with z hz
    have hb := hspace ⟨t₀, ht₀⟩ p hp z.2 hz.2
    change g (t₀, p) ≤ g (t₀, z.2) + _ at hb
    rw [htop, top_le_iff, ENNReal.add_eq_top] at hb
    have he : (L : ℝ≥0∞) * edist (extChartAt (𝓡 Q.lim.dim) p p)
        (extChartAt (𝓡 Q.lim.dim) p z.2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)
    exact (htime z.2 t₀ z.1).2.2.1.mpr (hb.resolve_right he)
  · intro hpositive hfinite
    let χ := extChartAt (𝓡 Q.lim.dim) p
    let G : (↥(interior Q.lim.times ∩ Iio T) ×
        EuclideanSpace ℝ (Fin Q.lim.dim)) → ℝ≥0∞ :=
      fun z => g (z.1, χ.symm z.2)
    change ∃ L : ℝ≥0, ∃ V : Set (↥(interior Q.lim.times ∩ Iio T) ×
      EuclideanSpace ℝ (Fin Q.lim.dim)),
      V ∈ 𝓝 (t₀, χ p) ∧ V ⊆ univ ×ˢ χ.target ∧
        (∀ z ∈ V, 0 < G z ∧ G z ≠ ⊤) ∧
        LipschitzOnWith L (fun z => (G z).toReal) V
    let η := (g (t₀, p)).toReal / 2
    have hrealpos : 0 < (g (t₀, p)).toReal :=
      ENNReal.toReal_pos_iff.mpr ⟨hpositive, hfinite.lt_top⟩
    have hη : 0 < η := half_pos hrealpos
    have hbase : g (t₀, p) ∈ Ioo (ENNReal.ofReal η) ⊤ :=
      ⟨(ENNReal.ofReal_lt_iff_lt_toReal hη.le hfinite).mpr (by dsimp [η]; linarith),
        hfinite.lt_top⟩
    have hnear : g ⁻¹' Ioo (ENNReal.ofReal η) ⊤ ∈ 𝓝 (t₀, p) :=
      g.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hbase)
    obtain ⟨At, hAt, Bx, hBx, hrect⟩ := mem_nhds_prod_iff.mp hnear
    let Vt := At ∩ Subtype.val ⁻¹' Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ)
    let Vx := Bx ∩ U
    let W := χ.target ∩ χ.symm ⁻¹' Vx
    have hVt : Vt ∈ 𝓝 t₀ := inter_mem hAt
      (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
    have hVx : Vx ∈ 𝓝 p := inter_mem hBx (hU.mem_nhds hp)
    have hW : W ∈ 𝓝 (χ p) := by
      apply inter_mem (extChartAt_target_mem_nhds p)
      apply (continuousAt_extChartAt_symm p).preimage_mem_nhds
      simpa only [χ, (extChartAt (𝓡 Q.lim.dim) p).left_inv (mem_extChartAt_source p)]
        using hVx
    have hval (t : ↥(interior Q.lim.times ∩ Iio T)) (ht : t ∈ Vt)
        (v : EuclideanSpace ℝ (Fin Q.lim.dim)) (hv : v ∈ W) :
        η < (g (t, χ.symm v)).toReal ∧ g (t, χ.symm v) ≠ ⊤ := by
      have hh := hrect (show (t, χ.symm v) ∈ At ×ˢ Bx from ⟨ht.1, hv.2.1⟩)
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hη.le hh.2.ne).mp hh.1, hh.2.ne⟩
    have hspatial (t : ↥(interior Q.lim.times ∩ Iio T)) (ht : t ∈ Vt)
        (v : EuclideanSpace ℝ (Fin Q.lim.dim)) (hv : v ∈ W)
        (w : EuclideanSpace ℝ (Fin Q.lim.dim)) (hw' : w ∈ W) :
        |(g (t, χ.symm v)).toReal - (g (t, χ.symm w)).toReal| ≤
          (L : ℝ) * dist v w := by
      have htcc : (t : ℝ) ∈ Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) :=
        ⟨ht.2.1.le, ht.2.2.le⟩
      have h₁ := hspace ⟨t, htcc⟩ (χ.symm v) hv.2.2 (χ.symm w) hw'.2.2
      have h₂ := hspace ⟨t, htcc⟩ (χ.symm w) hw'.2.2 (χ.symm v) hv.2.2
      change g (t, χ.symm v) ≤ g (t, χ.symm w) + L * edist (χ (χ.symm v))
        (χ (χ.symm w)) at h₁
      change g (t, χ.symm w) ≤ g (t, χ.symm v) + L * edist (χ (χ.symm w))
        (χ (χ.symm v)) at h₂
      rw [χ.right_inv hv.1, χ.right_inv hw'.1] at h₁ h₂
      rw [edist_comm w v] at h₂
      have hh := real_sub_bound (hval t ht v hv).2 (hval t ht w hw').2
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) h₁ h₂
      simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
        ENNReal.toReal_ofReal dist_nonneg] using hh
    let Ct : ℝ≥0 := ⟨2 * ((n : ℝ) ^ 2 + 1) / η, by positivity⟩
    have htemporal (s t : ↥(interior Q.lim.times ∩ Iio T)) (hs : s ∈ Vt)
        (ht : t ∈ Vt) (v : EuclideanSpace ℝ (Fin Q.lim.dim)) (hv : v ∈ W) :
        |(g (s, χ.symm v)).toReal - (g (t, χ.symm v)).toReal| ≤
          (Ct : ℝ) * dist s t := by
      have hh := (htime (χ.symm v) t s).2.2.2 (hval t ht v hv).2
      rw [abs_sub_comm (t : ℝ) s] at hh
      have hr := sub_bound_of_sq_bound hη (hval s hs v hv).1.le (hval t ht v hv).1.le hh
      change _ ≤ (2 * ((n : ℝ) ^ 2 + 1) / η) * dist s t
      simpa only [Subtype.dist_eq, Real.dist_eq] using hr
    refine ⟨L + Ct, Vt ×ˢ W, prod_mem_nhds hVt hW,
      (fun z hz => ⟨mem_univ _, hz.2.1⟩), ?_, ?_⟩
    · intro z hz
      have hh := hval z.1 hz.1 z.2 hz.2
      exact ⟨(ENNReal.toReal_pos_iff.mp (hη.trans hh.1)).1, hh.2⟩
    · apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro z hz w hw'
      change dist (g (z.1, χ.symm z.2)).toReal (g (w.1, χ.symm w.2)).toReal ≤ _
      calc
        _ ≤ |(g (z.1, χ.symm z.2)).toReal - (g (z.1, χ.symm w.2)).toReal| +
            |(g (z.1, χ.symm w.2)).toReal - (g (w.1, χ.symm w.2)).toReal| := by
          rw [Real.dist_eq]
          exact abs_sub_le _ _ _
        _ ≤ (L : ℝ) * dist z.2 w.2 + (Ct : ℝ) * dist z.1 w.1 :=
          add_le_add (hspatial z.1 hz.1 z.2 hz.2 w.2 hw'.2)
            (htemporal z.1 w.1 hz.1 hw'.1 w.2 hw'.2)
        _ ≤ (L : ℝ) * dist z w + (Ct : ℝ) * dist z w :=
          add_le_add (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_right _ _)
            L.coe_nonneg)
            (mul_le_mul_of_nonneg_left (by rw [Prod.dist_eq]; exact le_max_left _ _)
              Ct.coe_nonneg)
        _ = ((L + Ct : ℝ≥0) : ℝ) * dist z w := by rw [NNReal.coe_add, add_mul]

/-- The same uniquely selected radius keeps the complete P11 payload and also
has both local regularity branches, with no second choice of limit radius. -/
theorem exists_continuous_original_convergence_chart_radius_limit_locallyLipschitz
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ {A J : Set ℝ} (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
      (Q : ConvergenceChart P C J) (E : Set Pinf.flow.SpaceTime)
      (r : Pinf.flow.SpaceTime → ℝ≥0∞),
      Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
      (∀ z ∈ E, ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
        C.PointConvergesWithin
          (fun o => (MetricFlow.SmoothConvergence.extend z xs o).time)
          (fun o => (MetricFlow.SmoothConvergence.extend z xs o).point) ∅ →
        Tendsto (fun k => curvatureRadius (S k) (xs k).point.val (xs k).time)
          atTop (𝓝 (r z))) →
      ∃ N : ℕ, ∃ hadm : ∀ k, N ≤ k → interior Q.lim.times ⊆ (Q.chart k).openTimes,
        let F : ℕ → (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → ℝ≥0∞ :=
          fun k z => if hk : N ≤ k then
            curvatureRadius (S k)
              ((Q.chart k).slice ⟨z.1, (hadm k hk z.1.2.1).1⟩ (Q.toCarrier k z.2)).val z.1
            else 0
        let e : (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier) → Pinf.flow.SpaceTime :=
          fun z => Q.lim.toSpaceTime (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
        let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
        ∃! g : C(↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier, ℝ≥0∞),
          (((EqOn g (r ∘ e) (e ⁻¹' E) ∧
            (∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) ∧
            ∀ K : Set (↥(interior Q.lim.times ∩ Iio T) × Q.lim.Carrier),
              IsCompact K → TendstoUniformlyOn F g atTop K) ∧
            ∀ (p : Q.lim.Carrier) (s t : ↥(interior Q.lim.times ∩ Iio T)),
              g (t, p) ^ 2 ≤ g (s, p) ^ 2 +
                  ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
                g (s, p) ^ 2 ≤ g (t, p) ^ 2 +
                  ENNReal.ofReal (2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|) ∧
                (g (t, p) = ⊤ ↔ g (s, p) = ⊤) ∧
                (g (s, p) ≠ ⊤ →
                  |(g (t, p)).toReal ^ 2 - (g (s, p)).toReal ^ 2| ≤
                    2 * ((n : ℝ) ^ 2 + 1) * |(s : ℝ) - t|)) ∧
          (∀ (t : ↥(interior Q.lim.times ∩ Iio T)) (p q : Q.lim.Carrier),
            g (t, p) ≤ g (t, q) + riemannianEDistOf (Q.lim.metric t) p q) ∧
          ∀ (t₀ : ↥(interior Q.lim.times ∩ Iio T)) (p : Q.lim.Carrier),
            ∃ U : Set Q.lim.Carrier, IsOpen U ∧ p ∈ U ∧
              U ⊆ (extChartAt (𝓡 Q.lim.dim) p).source ∧
              ∃ L : ℝ≥0, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
                ∃ hw : Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) ⊆
                    interior Q.lim.times ∩ Iio T,
                  ∀ (t : Icc ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ))
                    (x : Q.lim.Carrier), x ∈ U → ∀ (y : Q.lim.Carrier), y ∈ U →
                    g (⟨t, hw t.2⟩, x) ≤ g (⟨t, hw t.2⟩, y) +
                      L * edist (extChartAt (𝓡 Q.lim.dim) p x)
                        (extChartAt (𝓡 Q.lim.dim) p y)) ∧
          ∀ (t₀ : ↥(interior Q.lim.times ∩ Iio T)) (p : Q.lim.Carrier),
            (g (t₀, p) = ⊤ → ∀ᶠ z in 𝓝 (t₀, p), g z = ⊤) ∧
            (0 < g (t₀, p) → g (t₀, p) ≠ ⊤ →
              let χ := extChartAt (𝓡 Q.lim.dim) p
              let G : (↥(interior Q.lim.times ∩ Iio T) ×
                EuclideanSpace ℝ (Fin Q.lim.dim)) → ℝ≥0∞ :=
                  fun z => g (z.1, χ.symm z.2)
              ∃ L : ℝ≥0, ∃ V : Set (↥(interior Q.lim.times ∩ Iio T) ×
                EuclideanSpace ℝ (Fin Q.lim.dim)),
                V ∈ 𝓝 (t₀, χ p) ∧ V ⊆ univ ×ˢ χ.target ∧
                  (∀ z ∈ V, 0 < G z ∧ G z ≠ ⊤) ∧
                  LipschitzOnWith L (fun z => (G z).toReal) V) := by
  classical
  intro sources domains P A J C Q E r hdense hdata
  obtain ⟨N, hadm, hlimit⟩ :=
    exists_continuous_original_convergence_chart_radius_limit_spatial S hi hleft hreg hf hK hT
      pole Pinf C Q E r hdense hdata
  refine ⟨N, hadm, ?_⟩
  intro F e
  let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
  obtain ⟨g, hg, huniq⟩ := hlimit
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · exact original_convergence_chart_radius_limit_locallyLipschitz S hi hleft hreg hf hK hT
      pole Pinf C Q N hadm g hg.1.1.2.1
  · intro g' hg'
    exact huniq g' hg'.1

end Bamler.SmoothFlow
