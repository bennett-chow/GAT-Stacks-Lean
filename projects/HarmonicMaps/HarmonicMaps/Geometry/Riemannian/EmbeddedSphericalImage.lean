/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ImmersionTangentCoordinates
import HarmonicMaps.Topology.MetricSpace.EmbeddedImageBuffer
import HarmonicMaps.MeasureTheory.ParametrizedSphericalImage
import HarmonicMaps.MeasureTheory.ImageLocalization
import HarmonicMaps.Geometry.Riemannian.SphericalMeasure
import HarmonicMaps.MeasureTheory.SharpSphericalImage
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Lindelof
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
import DifferentialGeometry.Topology.Manifold.OpenTarget

/-! # Sharp spherical image bounds for actual embedded C1 carriers

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- An embedded old branch has a uniform local spherical-image inequality on
every subset near its base point. The ambient coordinate projection is derived
from the physical tangent space and is controlled off the old image as well.
The metric compatibility is supplied by the canonical component construction. -/
theorem exists_finite_mass_ball_spherical_image_le_of_embedded_immersion
    (g : SmoothRiemannianMetric I M)
    (hm : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : P → M} {Q : M → M} {a : P} {Ω : Set P}
    (haΩ : a ∈ Ω)
    (hemb : Topology.IsEmbedding (fun x : Ω => f x))
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hQf : ContMDiffAt 𝓘(ℝ, P) I 1 (Q ∘ f) a)
    (hfi : Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    {L K C : ℝ≥0} (hLK : L < K) (hC : 1 < C)
    (hbound : ∀ v : P,
      Real.sqrt (g.inner (Q (f a)) (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)
        (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v))) :
    ∃ r : ℝ, 0 < r ∧
      Measure.sphericalHausdorffMeasure (Module.finrank ℝ P)
        (f '' Ω ∩ riemannianBallOf g (f a) r) ≠ (⊤ : ℝ≥0∞) ∧
      ∀ S ⊆ f '' Ω ∩ riemannianBallOf g (f a) r,
        Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) (Q '' S) ≤
          ((K * C : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
            Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) S := by
  classical
  let chi : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun q => metricChartEuclideanEquiv g (f a) (extChartAt I (f a) q)
  let F : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := chi ∘ f
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fderiv ℝ F a).toLinearMap.range
  let pi : M → T := fun q => T.orthogonalProjectionOnto (chi q - chi (f a))
  obtain ⟨e, _he, hae, h0e, hbase, _hiC, _hFRD, U, hU, h0U, hUt,
    W, hfW, _hWchart, hproj, hleft, hspeed, holdSpeed, _himage⟩ :=
    exists_tangent_coordinates_original_distance_bounds_with_old_speed
      g hf hQf hfi hLK hC hbound
  obtain ⟨b, hb, hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  let R : T → M := fun v => f (e.symm v)
  let V : Set P := e.source ∩ e ⁻¹' ball (0 : T) b
  have hea : e a = 0 := (congrArg e hbase).symm.trans (e.right_inv h0e)
  have heaB : e a ∈ ball (0 : T) b := by rw [hea]; exact mem_ball_self hb
  have hV : V ∈ 𝓝 a := inter_mem (e.open_source.mem_nhds hae)
    ((e.continuousOn.continuousAt (e.open_source.mem_nhds hae)).preimage_mem_nhds
      (isOpen_ball.mem_nhds heaB))
  have himageV : f '' V = R '' ball (0 : T) b := by
    dsimp only [V, R]
    rw [← e.symm_image_eq_source_inter_preimage (hbU.trans hUt), image_image]
  let aΩ : Ω := ⟨a, haΩ⟩
  have hVΩ : (Subtype.val : Ω → P) ⁻¹' V ∈ 𝓝 aΩ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV
  obtain ⟨r, hr, hbranch, hbuffer⟩ :=
    hemb.isInducing.exists_pos_ball_image_inter_subset hVΩ (W.isOpen.mem_nhds hfW)
  have hball : ball (f a) r = riemannianBallOf g (f a) r := by
    rw [← Metric.eball_ofReal]
    ext x
    change edist x (f a) < ENNReal.ofReal r ↔
      riemannianEDistOf g (f a) x < ENNReal.ofReal r
    rw [hm, riemannianEDistOf_comm g x (f a)]
  have hFapply (v : P) : fderiv ℝ F a v =
      (metricEuclideanFrame g (f a)).symm (mfderiv 𝓘(ℝ, P) I f a v) :=
    fderiv_metricChartEuclideanEquiv_comp_apply g hf v
  have hFi : Function.Injective (fderiv ℝ F a) := by
    intro v w hvw
    apply hfi
    apply (metricEuclideanFrame g (f a)).symm.injective
    rw [← hFapply v, ← hFapply w]
    exact hvw
  have hdim : Module.finrank ℝ T = Module.finrank ℝ P :=
    LinearMap.finrank_range_of_inj hFi
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  have hQLip : LipschitzOnWith K (Q ∘ R) U := by
    intro v hv w hw
    change edist (Q (f (e.symm v))) (Q (f (e.symm w))) ≤
      (K : ℝ≥0∞) * edist v w
    rw [hm]
    exact hspeed v hv w hw
  have hpiLip : LipschitzOnWith C pi (W : Set M) := by
    intro x hx y hy
    change edist (pi x) (pi y) ≤ (C : ℝ≥0∞) * edist x y
    rw [hm]
    exact hproj x hx y hy
  have hRlip : LipschitzOnWith (2 * C) R U := by
    intro v hv w hw
    change edist (f (e.symm v)) (f (e.symm w)) ≤
      ((2 * C : ℝ≥0) : ℝ≥0∞) * edist v w
    rw [hm]
    exact holdSpeed v hv w hw
  have hfullBall : f '' Ω ∩ riemannianBallOf g (f a) r ⊆ R '' ball (0 : T) b := by
    intro x hx
    have hxball : x ∈ ball (f a) r := by rw [hball]; exact hx.2
    obtain ⟨v, hvΩ, hvx⟩ := hx.1
    have hxrange : x ∈ range (fun y : Ω => f y) := ⟨⟨v, hvΩ⟩, hvx⟩
    obtain ⟨y, hyV, hyx⟩ := hbranch ⟨hxrange, hxball⟩
    rw [← himageV]
    exact ⟨(y : P), hyV, hyx⟩
  have hparam := (hRlip.mono hbU).sphericalHausdorffMeasure_image_le
  rw [Measure.sphericalHausdorffMeasure_ball (0 : T) hb] at hparam
  have hboundFinite : ((2 * C : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ T *
      ENNReal.ofReal b ^ Module.finrank ℝ T ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hfinite : Measure.sphericalHausdorffMeasure (Module.finrank ℝ P)
      (f '' Ω ∩ riemannianBallOf g (f a) r) ≠ (⊤ : ℝ≥0∞) := by
    rw [← hdim]
    exact ne_top_of_le_ne_top hboundFinite ((measure_mono hfullBall).trans hparam)
  refine ⟨r, hr, hfinite, ?_⟩
  intro S hS
  have hSob : S ⊆ f '' Ω ∩ ball (f a) r := by rw [hball]; exact hS
  have hSU : S ⊆ R '' U := (hS.trans hfullBall).trans (image_mono hbU)
  have hmass := Measure.sphericalHausdorffMeasure_image_le_of_buffered_parametrization
    (R := R) (Q := Q) (pi := pi) (U := U) (T := (W : Set M))
    (zero_lt_one.trans hC) hQLip hpiLip (fun v hv => (hleft v hv).2) hSU hr
    (fun x hx => hbuffer x (hSob hx).2)
  simpa only [hdim] using hmass

/-- Compatibility projection of the same construction, retaining the original
local image-bound interface while the primary also supplies finite old mass. -/
theorem exists_ball_spherical_image_le_of_embedded_immersion
    (g : SmoothRiemannianMetric I M)
    (hm : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : P → M} {Q : M → M} {a : P} {Ω : Set P}
    (haΩ : a ∈ Ω)
    (hemb : Topology.IsEmbedding (fun x : Ω => f x))
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hQf : ContMDiffAt 𝓘(ℝ, P) I 1 (Q ∘ f) a)
    (hfi : Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    {L K C : ℝ≥0} (hLK : L < K) (hC : 1 < C)
    (hbound : ∀ v : P,
      Real.sqrt (g.inner (Q (f a)) (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)
        (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v))) :
    ∃ r : ℝ, 0 < r ∧ ∀ S ⊆ f '' Ω ∩ riemannianBallOf g (f a) r,
      Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) (Q '' S) ≤
        ((K * C : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
          Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) S := by
  obtain ⟨r, hr, _hfinite, hbound⟩ :=
    exists_finite_mass_ball_spherical_image_le_of_embedded_immersion
      g hm haΩ hemb hf hQf hfi hLK hC hbound
  exact ⟨r, hr, hbound⟩

end DifferentialGeometry.Geometry.Metric

end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On the canonical original-distance component, the local embedded-branch
estimate is exactly an inequality for original ambient geodesic-ball covers.
The update and old parametrization are supplied as actual maps on this component;
no global completeness or connectedness of the ambient manifold is required. -/
theorem exists_ball_original_spherical_image_le_of_component_embedded_immersion
    (g : SmoothRiemannianMetric I M) (p : M) :
    let C₀ := connectedComponentOpen (I := I) p
    ∀ (f : P → C₀) (Q : C₀ → C₀) (a : P) (Ω : Set P), a ∈ Ω →
    Topology.IsEmbedding (fun x : Ω => f x) →
    ContMDiffAt 𝓘(ℝ, P) I 1 f a →
    ContMDiffAt 𝓘(ℝ, P) I 1 (Q ∘ f) a →
    Function.Injective (mfderiv 𝓘(ℝ, P) I f a) →
    ∀ (L K C : ℝ≥0), L < K → 1 < C →
    (∀ v : P,
      Real.sqrt ((g.restrictOpen C₀).inner (Q (f a))
        (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v) (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)) ≤
      (L : ℝ) * Real.sqrt ((g.restrictOpen C₀).inner (f a)
        (mfderiv 𝓘(ℝ, P) I f a v) (mfderiv 𝓘(ℝ, P) I f a v))) →
    ∃ r : ℝ, 0 < r ∧
      ∀ S ⊆ f '' Ω ∩ (Subtype.val : C₀ → M) ⁻¹' riemannianBallOf g (f a : M) r,
        (⨆ (δ : ℝ) (_ : 0 < δ),
          ⨅ (J : Set ℕ) (x : J → M) (t : J → ℝ) (_ : ∀ i, 0 < t i)
            (_ : ∀ i, t i ≤ δ)
            (_ : (Subtype.val : C₀ → M) '' (Q '' S) ⊆
              ⋃ i, riemannianBallOf g (x i) (t i)),
              ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ P) ≤
          ((K * C : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
            (⨆ (δ : ℝ) (_ : 0 < δ),
              ⨅ (J : Set ℕ) (x : J → M) (t : J → ℝ) (_ : ∀ i, 0 < t i)
                (_ : ∀ i, t i ≤ δ)
                (_ : (Subtype.val : C₀ → M) '' S ⊆
                  ⋃ i, riemannianBallOf g (x i) (t i)),
                  ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ P) := by
  classical
  dsimp only
  intro f Q a Ω haΩ hemb hf hQf hfi L K C hLK hC hbound
  let C₀ := connectedComponentOpen (I := I) p
  obtain ⟨m₀, htop, hm₀, _hball⟩ := exists_metricSpace_connectedComponentOpen g p
  let m : MetricSpace C₀ := m₀.replaceTopology htop.symm
  let : MetricSpace C₀ := m
  let : MeasurableSpace C₀ := borel C₀
  let : BorelSpace C₀ := ⟨rfl⟩
  have hm : ∀ x y : C₀, edist x y = riemannianEDistOf g (x : M) (y : M) := hm₀
  have hmc : ∀ x y : C₀, edist x y = riemannianEDistOf (g.restrictOpen C₀) x y := by
    intro x y
    exact (hm x y).trans
      (DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p x y).symm
  obtain ⟨r, hr, hlocal⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_ball_spherical_image_le_of_embedded_immersion
      (g.restrictOpen C₀) hmc haΩ hemb hf hQf hfi hLK hC hbound
  refine ⟨r, hr, ?_⟩
  intro S hS
  have hSC : S ⊆ f '' Ω ∩ riemannianBallOf (g.restrictOpen C₀) (f a) r := by
    intro x hx
    refine ⟨(hS hx).1, ?_⟩
    change riemannianEDistOf (g.restrictOpen C₀) (f a) x < ENNReal.ofReal r
    rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p (f a) x]
    exact (hS hx).2
  have hold := sphericalHausdorffMeasure_connectedComponent_apply
    g p m hm (Module.finrank ℝ P) ((Subtype.val : C₀ → M) '' S)
    (by rintro _ ⟨x, _hx, rfl⟩; exact x.property)
  have hnew := sphericalHausdorffMeasure_connectedComponent_apply
    g p m hm (Module.finrank ℝ P) ((Subtype.val : C₀ → M) '' (Q '' S))
    (by rintro _ ⟨x, _hx, rfl⟩; exact x.property)
  have hpre (T : Set C₀) : (Subtype.val : C₀ → M) ⁻¹'
      ((Subtype.val : C₀ → M) '' T) = T :=
    Set.preimage_image_eq T Subtype.coe_injective
  rw [← hold, ← hnew, hpre, hpre]
  exact hlocal S hSC

end DifferentialGeometry.Geometry.Riemannian

end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- An actual embedded C1 carrier has the sharp spherical image bound from
the original-metric tangent comparison. Its local old mass is derived before
removing slack, so neither finite total mass nor a positive tangent bound is
required. The parameter carrier and queried subset need not be measurable. -/
theorem sphericalHausdorffMeasure_image_le_of_embedded_immersion
    (g : SmoothRiemannianMetric I M)
    (hm : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : P → M} {Q : M → M} {Ω : Set P}
    (hemb : Topology.IsEmbedding (fun x : Ω => f x))
    (hf : ∀ a ∈ Ω, ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hQf : ∀ a ∈ Ω, ContMDiffAt 𝓘(ℝ, P) I 1 (Q ∘ f) a)
    (hfi : ∀ a ∈ Ω, Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    (L : ℝ≥0)
    (hbound : ∀ a ∈ Ω, ∀ v : P,
      Real.sqrt (g.inner (Q (f a)) (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)
        (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v)))
    (S : Set M) (hS : S ⊆ f '' Ω) :
    Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) (Q '' S) ≤
      (L : ℝ≥0∞) ^ Module.finrank ℝ P *
        Measure.sphericalHausdorffMeasure (Module.finrank ℝ P) S := by
  have hrange : range (fun x : Ω => f x) = f '' Ω := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hΓ : IsLindelof (f '' Ω) := by
    rw [← hrange]
    exact isLindelof_range hemb.continuous
  have hball (x : M) (r : ℝ) : ball x r = riemannianBallOf g x r := by
    rw [← Metric.eball_ofReal]
    ext y
    change edist y x < ENNReal.ofReal r ↔
      riemannianEDistOf g x y < ENNReal.ofReal r
    rw [hm, riemannianEDistOf_comm g y x]
  apply MeasureTheory.measure_image_le_of_locally_slack_le
    (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P))
    (Measure.sphericalHausdorffMeasure (Module.finrank ℝ P)) Q L
    (Module.finrank ℝ P) hΓ ?_ ?_ S hS
  · rintro x ⟨a, ha, rfl⟩
    obtain ⟨r, hr, hfinite, _hlocal⟩ :=
      exists_finite_mass_ball_spherical_image_le_of_embedded_immersion
        g hm ha hemb (hf a ha) (hQf a ha) (hfi a ha)
        (K := L + 1) (C := 2) (lt_add_of_pos_right L zero_lt_one)
        (by norm_num) (hbound a ha)
    refine ⟨ball (f a) r, isOpen_ball, mem_ball_self hr, ?_⟩
    rw [hball]
    exact hfinite
  · intro K C hLK hC
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨r, hr, _hfinite, hlocal⟩ :=
      exists_finite_mass_ball_spherical_image_le_of_embedded_immersion
        g hm ha hemb (hf a ha) (hQf a ha) (hfi a ha) hLK hC (hbound a ha)
    refine ⟨ball (f a) r, isOpen_ball, mem_ball_self hr, ?_⟩
    intro T hT
    apply hlocal T
    rwa [hball] at hT

end DifferentialGeometry.Geometry.Metric

end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The sharp embedded-carrier image inequality expressed entirely with
original ambient geodesic-ball covers. The old parametrization and update are
actual maps into and on the canonical component; their ambient corestriction
is a separate application, not an assumption that has been silently proved. -/
theorem original_spherical_image_le_of_component_embedded_immersion
    (g : SmoothRiemannianMetric I M) (p : M) :
    let C₀ := connectedComponentOpen (I := I) p
    ∀ (f : P → C₀) (Q : C₀ → C₀) (Ω : Set P),
    Topology.IsEmbedding (fun x : Ω => f x) →
    (∀ a ∈ Ω, ContMDiffAt 𝓘(ℝ, P) I 1 f a) →
    (∀ a ∈ Ω, ContMDiffAt 𝓘(ℝ, P) I 1 (Q ∘ f) a) →
    (∀ a ∈ Ω, Function.Injective (mfderiv 𝓘(ℝ, P) I f a)) →
    ∀ (L : ℝ≥0),
    (∀ a ∈ Ω, ∀ v : P,
      Real.sqrt ((g.restrictOpen C₀).inner (Q (f a))
        (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v) (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)) ≤
      (L : ℝ) * Real.sqrt ((g.restrictOpen C₀).inner (f a)
        (mfderiv 𝓘(ℝ, P) I f a v) (mfderiv 𝓘(ℝ, P) I f a v))) →
    ∀ (S : Set C₀), S ⊆ f '' Ω →
      (⨆ (δ : ℝ) (_ : 0 < δ),
        ⨅ (J : Set ℕ) (x : J → M) (t : J → ℝ) (_ : ∀ i, 0 < t i)
          (_ : ∀ i, t i ≤ δ)
          (_ : (Subtype.val : C₀ → M) '' (Q '' S) ⊆
            ⋃ i, riemannianBallOf g (x i) (t i)),
            ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ P) ≤
        (L : ℝ≥0∞) ^ Module.finrank ℝ P *
          (⨆ (δ : ℝ) (_ : 0 < δ),
            ⨅ (J : Set ℕ) (x : J → M) (t : J → ℝ) (_ : ∀ i, 0 < t i)
              (_ : ∀ i, t i ≤ δ)
              (_ : (Subtype.val : C₀ → M) '' S ⊆
                ⋃ i, riemannianBallOf g (x i) (t i)),
                ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ P) := by
  classical
  dsimp only
  intro f Q Ω hemb hf hQf hfi L hbound S hS
  let C₀ := connectedComponentOpen (I := I) p
  obtain ⟨m₀, htop, hm₀, _hball⟩ := exists_metricSpace_connectedComponentOpen g p
  let m : MetricSpace C₀ := m₀.replaceTopology htop.symm
  let : MetricSpace C₀ := m
  let : MeasurableSpace C₀ := borel C₀
  let : BorelSpace C₀ := ⟨rfl⟩
  have hm : ∀ x y : C₀, edist x y = riemannianEDistOf g (x : M) (y : M) := hm₀
  have hmc : ∀ x y : C₀, edist x y = riemannianEDistOf (g.restrictOpen C₀) x y := by
    intro x y
    exact (hm x y).trans
      (DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g p x y).symm
  have hmass := Geometry.Metric.sphericalHausdorffMeasure_image_le_of_embedded_immersion
    (g.restrictOpen C₀) hmc hemb hf hQf hfi L hbound S hS
  have hold := sphericalHausdorffMeasure_connectedComponent_apply
    g p m hm (Module.finrank ℝ P) ((Subtype.val : C₀ → M) '' S)
    (by rintro _ ⟨x, _hx, rfl⟩; exact x.property)
  have hnew := sphericalHausdorffMeasure_connectedComponent_apply
    g p m hm (Module.finrank ℝ P) ((Subtype.val : C₀ → M) '' (Q '' S))
    (by rintro _ ⟨x, _hx, rfl⟩; exact x.property)
  have hpre (T : Set C₀) : (Subtype.val : C₀ → M) ⁻¹'
      ((Subtype.val : C₀ → M) '' T) = T :=
    Set.preimage_image_eq T Subtype.coe_injective
  rw [← hold, ← hnew, hpre, hpre]
  exact hmass

end DifferentialGeometry.Geometry.Riemannian

end

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- An actual ambient update has the sharp original spherical image bound
on an embedded C1 carrier when its tangent norm is bounded by L times the
old tangent norm and both images lie in the same canonical component.
There is no measurability or finite-mass assumption on the queried subset. -/
theorem original_spherical_image_le_of_ambient_embedded_immersion
    (g : SmoothRiemannianMetric I M) (p : M)
    {f : P → M} {Q : M → M} {Ω : Set P}
    (hemb : Topology.IsEmbedding (fun x : Ω => f x))
    (hf : ∀ a ∈ Ω, ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hQf : ∀ a ∈ Ω, ContMDiffAt 𝓘(ℝ, P) I 1 (Q ∘ f) a)
    (hfi : ∀ a ∈ Ω, Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    (hfcomponent : f '' Ω ⊆ connectedComponentOpen (I := I) p)
    (hQcomponent : Q '' (f '' Ω) ⊆ connectedComponentOpen (I := I) p)
    (L : ℝ≥0)
    (hbound : ∀ a ∈ Ω, ∀ v : P,
      Real.sqrt (g.inner (Q (f a)) (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)
        (mfderiv 𝓘(ℝ, P) I (Q ∘ f) a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v)))
    (S : Set M) (hS : S ⊆ f '' Ω) :
    (⨆ (δ : ℝ) (_ : 0 < δ),
      ⨅ (J : Set ℕ) (x : J → M) (t : J → ℝ) (_ : ∀ i, 0 < t i)
        (_ : ∀ i, t i ≤ δ)
        (_ : Q '' S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
          ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ P) ≤
      (L : ℝ≥0∞) ^ Module.finrank ℝ P *
        (⨆ (δ : ℝ) (_ : 0 < δ),
          ⨅ (J : Set ℕ) (x : J → M) (t : J → ℝ) (_ : ∀ i, 0 < t i)
            (_ : ∀ i, t i ≤ δ)
            (_ : S ⊆ ⋃ i, riemannianBallOf g (x i) (t i)),
              ∑' i, ENNReal.ofReal (t i) ^ Module.finrank ℝ P) := by
  classical
  let C := connectedComponentOpen (I := I) p
  let fC : P → C := fun x =>
    if hx : f x ∈ C then ⟨f x, hx⟩ else connectedComponentPoint (I := I) p
  let QC : C → C := fun x =>
    if hx : Q (x : M) ∈ C then ⟨Q (x : M), hx⟩
    else connectedComponentPoint (I := I) p
  have hfVal (x : P) (hx : f x ∈ C) : (fC x : M) = f x := by
    simp only [fC, dite_eq_left hx]
  have hQVal (x : C) (hx : Q (x : M) ∈ C) : (QC x : M) = Q (x : M) := by
    simp only [QC, dite_eq_left hx]
  have hfMem (a : P) (ha : a ∈ Ω) : f a ∈ C :=
    hfcomponent ⟨a, ha, rfl⟩
  have hQMem (a : P) (ha : a ∈ Ω) : Q (f a) ∈ C :=
    hQcomponent ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
  have hfGerm (a : P) (ha : a ∈ Ω) :
      ((Subtype.val : C → M) ∘ fC) =ᶠ[𝓝 a] f := by
    filter_upwards [(hf a ha).continuousAt.preimage_mem_nhds
      (C.isOpen.mem_nhds (hfMem a ha))] with x hx
    exact hfVal x hx
  have hQfGerm (a : P) (ha : a ∈ Ω) :
      ((Subtype.val : C → M) ∘ (QC ∘ fC)) =ᶠ[𝓝 a] (Q ∘ f) := by
    filter_upwards [(hf a ha).continuousAt.preimage_mem_nhds
      (C.isOpen.mem_nhds (hfMem a ha)),
      (hQf a ha).continuousAt.preimage_mem_nhds
        (C.isOpen.mem_nhds (hQMem a ha))] with x hfx hQfx
    have hfv := hfVal x hfx
    have hqc : Q (fC x : M) ∈ C := by
      rw [hfv]
      exact hQfx
    exact (hQVal (fC x) hqc).trans (congrArg Q hfv)
  have hQfVal (a : P) (ha : a ∈ Ω) : (QC (fC a) : M) = Q (f a) :=
    (hQfGerm a ha).self_of_nhds
  have hfCC1 (a : P) (ha : a ∈ Ω) : ContMDiffAt 𝓘(ℝ, P) I 1 fC a := by
    apply (DifferentialGeometry.Manifold.contMDiffAt_subtypeVal_comp_iff C fC a).mp
    exact (hf a ha).congr_of_eventuallyEq (hfGerm a ha)
  have hQfCC1 (a : P) (ha : a ∈ Ω) :
      ContMDiffAt 𝓘(ℝ, P) I 1 (QC ∘ fC) a := by
    apply (DifferentialGeometry.Manifold.contMDiffAt_subtypeVal_comp_iff
      C (QC ∘ fC) a).mp
    exact (hQf a ha).congr_of_eventuallyEq (hQfGerm a ha)
  have hfD (a : P) (ha : a ∈ Ω) :
      mfderiv 𝓘(ℝ, P) I fC a = mfderiv 𝓘(ℝ, P) I f a := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp C fC a]
    exact (hfGerm a ha).mfderiv_eq
  have hQfD (a : P) (ha : a ∈ Ω) :
      mfderiv 𝓘(ℝ, P) I (QC ∘ fC) a = mfderiv 𝓘(ℝ, P) I (Q ∘ f) a := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp C (QC ∘ fC) a]
    exact (hQfGerm a ha).mfderiv_eq
  have hfiC (a : P) (ha : a ∈ Ω) :
      Function.Injective (mfderiv 𝓘(ℝ, P) I fC a) := by
    rw [hfD a ha]
    exact hfi a ha
  have hboundC (a : P) (ha : a ∈ Ω) (v : P) :
      Real.sqrt ((g.restrictOpen C).inner (QC (fC a))
        (mfderiv 𝓘(ℝ, P) I (QC ∘ fC) a v)
        (mfderiv 𝓘(ℝ, P) I (QC ∘ fC) a v)) ≤
      (L : ℝ) * Real.sqrt ((g.restrictOpen C).inner (fC a)
        (mfderiv 𝓘(ℝ, P) I fC a v) (mfderiv 𝓘(ℝ, P) I fC a v)) := by
    simp only [SmoothRiemannianMetric.restrictOpen_inner]
    rw [hQfD a ha, hfD a ha, hQfVal a ha, hfVal a (hfMem a ha)]
    exact hbound a ha v
  have hembC : Topology.IsEmbedding (fun x : Ω => fC x) := by
    have heq : (fun x : Ω => fC x) =
        Set.codRestrict (fun x : Ω => f x) (C : Set M)
          (fun x => hfMem x x.property) := by
      funext x
      exact Subtype.ext (hfVal x (hfMem x x.property))
    rw [heq]
    exact hemb.codRestrict (C : Set M) (fun x => hfMem x x.property)
  let SC : Set C := (Subtype.val : C → M) ⁻¹' S
  have hSC : SC ⊆ fC '' Ω := by
    intro y hy
    obtain ⟨a, ha, hfa⟩ := hS hy
    refine ⟨a, ha, ?_⟩
    exact Subtype.ext ((hfVal a (hfMem a ha)).trans hfa)
  have hScomponent : S ⊆ (C : Set M) := hS.trans hfcomponent
  have holdImage : (Subtype.val : C → M) '' SC = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      exact ⟨⟨x, hScomponent hx⟩, hx, rfl⟩
  have hnewImage : (Subtype.val : C → M) '' (QC '' SC) = Q '' S := by
    apply Subset.antisymm
    · rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨(x : M), hx, ?_⟩
      exact (hQVal x (hQcomponent ⟨(x : M), hS hx, rfl⟩)).symm
    · rintro _ ⟨x, hx, rfl⟩
      let xC : C := ⟨x, hScomponent hx⟩
      refine ⟨QC xC, ⟨xC, hx, rfl⟩, ?_⟩
      exact hQVal xC (hQcomponent ⟨x, hS hx, rfl⟩)
  have hmass := original_spherical_image_le_of_component_embedded_immersion
    g p fC QC Ω hembC hfCC1 hQfCC1 hfiC L hboundC SC hSC
  rw [hnewImage, holdImage] at hmass
  exact hmass

end DifferentialGeometry.Geometry.Riemannian

end
