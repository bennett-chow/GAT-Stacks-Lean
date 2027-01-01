import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass

/-!
# Geometric choices and the supplied integral fundamental class

The metric and smooth orientation are produced from the usual manifold hypotheses.
Compatibility with an integral fundamental class is measured using an explicit model
orientation and an explicit generator of the model's integral local homology. This
calibration records the sign comparison; it does not assert a de Rham integration
normalization for that generator.
-/

noncomputable section
open Set Module Bundle CategoryTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open Classical
open scoped Manifold Topology ContDiff

namespace IndexTheory.Index

universe u v

/-- A compact Hausdorff smooth manifold admits a genuine smooth Riemannian metric. -/
theorem exists_smoothMetric_of_compact
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type v} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] :
    Nonempty (SmoothRiemannianMetric I M) :=
  nonempty_contMDiffRiemannianMetric_of_sigmaCompact

/-- Simple connectivity supplies a smooth tangent orientation without choosing a
fundamental class. Its sign is not fixed by this existence statement. -/
theorem exists_smoothOrientation_of_simplyConnected
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [SimplyConnectedSpace M] :
    Nonempty (SmoothOrientation 𝓘(ℝ, E) M) := by
  obtain ⟨o⟩ := exists_manifoldOrientation_of_simply_connected
    (E := E) (M := M) rfl
  exact ⟨smoothOrientationOfManifoldOrientation 𝓘(ℝ, E) o⟩

/-- Both auxiliary geometric choices follow from the original compact, Hausdorff,
smooth, simply connected manifold hypotheses. -/
theorem exists_smoothMetric_smoothOrientation
    {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] :
    Nonempty (SmoothRiemannianMetric 𝓘(ℝ, E) M × SmoothOrientation 𝓘(ℝ, E) M) := by
  obtain ⟨g⟩ := exists_smoothMetric_of_compact (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨o⟩ := exists_smoothOrientation_of_simplyConnected (E := E) (M := M)
  exact ⟨g, o⟩

/-- Two integral generators of the same cyclic group differ only by sign. -/
theorem eq_or_eq_neg_of_bijective_zsmul
    {A : Type*} [AddCommGroup A] {c d : A}
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (hd : Function.Bijective (fun k : ℤ => k • d)) : d = c ∨ d = -c := by
  obtain ⟨m, hm⟩ := hc.surjective d
  obtain ⟨n, hn⟩ := hd.surjective c
  have hnm : n * m = 1 := hc.injective (by simpa [mul_smul, hm] using hn)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (by simpa [mul_comm] using hnm) with h | h
  · left
    simpa [h] using hm.symm
  · right
    simpa [h] using hm.symm

section CalibratedClass

variable {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]

/-- Actual local singular homology in a chart, translated so that the basepoint is
the origin of the model. -/
def normalizedChartLocalHomologyEquiv (n : ℕ) (p x : M)
    (hx : x ∈ (chartAt E p).source) :
    integralLocalHomology n x ≃ₗ[ℤ] integralLocalHomology n (0 : E) :=
  (integralLocalHomologyOpenPartialHomeomorphIso n (chartAt E p) x hx ≪≫
    integralRelativeHomologyHomeomorphIso n (Homeomorph.subRight (chartAt E p x))
      ({chartAt E p x}ᶜ : Set E) {0}ᶜ
      (fun _ hz => sub_ne_zero.mpr hz)
      (fun z hz heq => by
        apply hz
        change z + chartAt E p x = chartAt E p x at heq
        exact add_right_cancel (heq.trans (zero_add _).symm))).toLinearEquiv

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Integral local restrictions of `u` agree with a smooth orientation under the
specified model calibration `(ω,c)`, in every chart. -/
def IsCalibratedFundamentalClass
    {n : ℕ}
    (omega : Orientation ℝ E (Fin (finrank ℝ E)))
    (c : integralLocalHomology n (0 : E))
    (o : SmoothOrientation 𝓘(ℝ, E) M)
    (u : integralSingularHomology n M) : Prop :=
  ∀ (p x : M) (hx : x ∈ (chartAt E p).source),
    normalizedChartLocalHomologyEquiv n p x hx
        (integralAbsoluteToRelative n ({x}ᶜ : Set M) u) =
      if Orientation.map _ (tangentChartEquiv 𝓘(ℝ, E) M p x hx) (o.val x) = omega
        then c else -c

/-- A supplied integral fundamental class determines a smooth orientation after
the model orientation/local-homology calibration has been fixed. The resulting
chart equations concern that same supplied class, rather than a replacement. -/
theorem exists_smoothOrientation_calibratedFundamentalClass
    [CompactSpace M] [SimplyConnectedSpace M]
    (omega : Orientation ℝ E (Fin (finrank ℝ E)))
    (c : integralLocalHomology (finrank ℝ E) (0 : E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (u : integralSingularHomology (finrank ℝ E) M)
    (hu : ∀ x : M, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative (finrank ℝ E) ({x}ᶜ : Set M) u)) :
    ∃ o : SmoothOrientation 𝓘(ℝ, E) M, IsCalibratedFundamentalClass omega c o u := by
  let p : M := Classical.arbitrary M
  let e := normalizedChartLocalHomologyEquiv (finrank ℝ E) p p (mem_chart_source E p)
  have hd : Function.Bijective (fun k : ℤ =>
      k • e (integralAbsoluteToRelative (finrank ℝ E) ({p}ᶜ : Set M) u)) := by
    simpa only [Function.comp_def, map_zsmul] using e.bijective.comp (hu p)
  have hsign : ∃ delta : Orientation ℝ E (Fin (finrank ℝ E)),
      e (integralAbsoluteToRelative (finrank ℝ E) ({p}ᶜ : Set M) u) =
        if delta = omega then c else -c := by
    rcases eq_or_eq_neg_of_bijective_zsmul hc hd with h | h
    · exact ⟨omega, by simpa using h⟩
    · exact ⟨-omega, by
        simpa only [(Module.Ray.ne_neg_self omega).symm, ite_false] using h⟩
  obtain ⟨delta, hdelta⟩ := hsign
  let A := tangentChartEquiv 𝓘(ℝ, E) M p p (mem_chart_source E p)
  obtain ⟨v, hv, hlocal⟩ := exists_tangent_orientation_locality_of_simplyConnected
    (E := E) p ((Orientation.map _ A).symm delta)
  obtain ⟨a, ha, -, -, -⟩ := exists_unique_absolute_generator_of_tangent_orientation_locality
    v omega c hc hlocal
  have hcenter : Orientation.map _ A (v p) = delta := by
    rw [hv]
    exact (Orientation.map _ A).apply_symm_apply delta
  have hau : a = u := by
    apply (integralAbsoluteToRelative_bijective_of_local_generators
      (E := E) (finrank ℝ E) le_rfl u hu p).injective
    apply e.injective
    have h := ha p p (mem_chart_source E p)
    change e (integralAbsoluteToRelative (finrank ℝ E) ({p}ᶜ : Set M) a) =
      if Orientation.map _ A (v p) = omega then c else -c at h
    rw [hcenter] at h
    exact h.trans hdelta.symm
  have hcompat : DifferentialGeometry.VectorBundle.IsCompatibleOrientation
      (F := E) (TangentSpace 𝓘(ℝ, E)) v := by
    intro x
    obtain ⟨U, hUs, hUopen, hx, hU⟩ := hlocal x
    refine ⟨trivializationAt E (TangentSpace 𝓘(ℝ, E)) x, inferInstance,
      U, hUopen.mem_nhds hx, hUs,
      Orientation.map _ (tangentChartEquiv 𝓘(ℝ, E) M x x (mem_chart_source E x))
        (v x), ?_⟩
    exact hU
  obtain ⟨O, hO⟩ := exists_manifoldOrientation_eq_of_compatibleOrientation
    𝓘(ℝ, E) rfl v hcompat
  refine ⟨smoothOrientationOfManifoldOrientation 𝓘(ℝ, E) O, ?_⟩
  intro p x hx
  change normalizedChartLocalHomologyEquiv (finrank ℝ E) p x hx
      (integralAbsoluteToRelative (finrank ℝ E) ({x}ᶜ : Set M) u) =
    if Orientation.map _ (tangentChartEquiv 𝓘(ℝ, E) M p x hx) (O.orientation x) = omega
      then c else -c
  rw [hO, ← hau]
  exact ha p x hx

/-- The supplied-class bridge with its topological degree written explicitly. -/
theorem exists_smoothOrientation_calibratedFundamentalClass_of_finrank_eq
    [CompactSpace M] [SimplyConnectedSpace M] {n : ℕ}
    (hdim : finrank ℝ E = n)
    (omega : Orientation ℝ E (Fin (finrank ℝ E)))
    (c : integralLocalHomology n (0 : E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (u : integralSingularHomology n M)
    (hu : ∀ x : M, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative n ({x}ᶜ : Set M) u)) :
    ∃ o : SmoothOrientation 𝓘(ℝ, E) M, IsCalibratedFundamentalClass omega c o u := by
  subst n
  exact exists_smoothOrientation_calibratedFundamentalClass omega c hc u hu

end CalibratedClass

/-- Metric existence and the supplied-class orientation comparison are independent
constructions, combined here without additional geometric hypotheses. -/
theorem exists_smoothMetric_calibratedFundamentalClass
    {E M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
    [SimplyConnectedSpace M] {n : ℕ} (hdim : finrank ℝ E = n)
    (omega : Orientation ℝ E (Fin (finrank ℝ E)))
    (c : integralLocalHomology n (0 : E))
    (hc : Function.Bijective (fun k : ℤ => k • c))
    (u : integralSingularHomology n M)
    (hu : ∀ x : M, Function.Bijective
      (fun k : ℤ => k • integralAbsoluteToRelative n ({x}ᶜ : Set M) u)) :
    ∃ (_g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : SmoothOrientation 𝓘(ℝ, E) M),
      IsCalibratedFundamentalClass omega c o u := by
  obtain ⟨g⟩ := exists_smoothMetric_of_compact (I := 𝓘(ℝ, E)) (M := M)
  obtain ⟨o, ho⟩ := exists_smoothOrientation_calibratedFundamentalClass_of_finrank_eq
    hdim omega c hc u hu
  exact ⟨g, o, ho⟩

end IndexTheory.Index
