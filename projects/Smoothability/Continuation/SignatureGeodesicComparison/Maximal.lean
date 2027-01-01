import Continuation.SignatureGeodesicComparison.Interval

/-! The original chosen maximal geodesic agrees everywhere with the native flow. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def maximalGeodesicChosenCurve
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {t : ℝ} (h : HasGeodesicAt (I := I) g p v t) :
    ℝ → M :=
  Classical.choose h

lemma maximalGeodesicChosenCurve_spec
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {t : ℝ} (h : HasGeodesicAt (I := I) g p v t) :
    ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ (0 : ℝ) ∈ J ∧ t ∈ J ∧
      IsGeodesicOnWithInitial (I := I) g
        (maximalGeodesicChosenCurve (I := I) g p v h) J p v :=
  Classical.choose_spec h

def maximalGeodesic
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    (t : ℝ) : M :=
  letI : Decidable (HasGeodesicAt (I := I) g p v t) := Classical.dec _
  if h : HasGeodesicAt (I := I) g p v t then
    maximalGeodesicChosenCurve (I := I) g p v h t
  else p

lemma maximalGeodesic_of_not_mem
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} (ht : t ∉ maximalGeodesicInterval (I := I) g p v) :
    maximalGeodesic (I := I) g p v t = p := by
  unfold maximalGeodesic
  let : Decidable (HasGeodesicAt (I := I) g p v t) := Classical.dec _
  exact dite_eq_right ht

lemma maximalGeodesic_of_mem
    {g : SmoothRiemannianMetric I M} {p : M} {v : TangentSpace I p}
    {t : ℝ} (h : t ∈ maximalGeodesicInterval (I := I) g p v) :
    maximalGeodesic (I := I) g p v t =
      maximalGeodesicChosenCurve (I := I) g p v h t := by
  unfold maximalGeodesic
  let : Decidable (HasGeodesicAt (I := I) g p v t) := Classical.dec _
  exact dite_eq_left h

theorem maximalGeodesic_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    maximalGeodesic (I := I) g p v 0 = p := by
  have h0 := zero_mem_maximalGeodesicInterval (I := I) g p v
  rw [maximalGeodesic_of_mem (I := I) (g := g) (p := p) (v := v) h0]
  obtain ⟨_J, _hJ, _hJ_conn, _h0J, _h0J', hγ⟩ :=
    maximalGeodesicChosenCurve_spec (I := I) g p v h0
  exact hγ.start_eq


/-- The original time-dependent classical choices form the same maximal flow projection,
including the prescribed value outside the existence interval. -/
theorem maximalGeodesic_eq_maximalIntegralCurve [I.Boundaryless]
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) (t : ℝ) :
    maximalGeodesic g p v t =
      (maximalIntegralCurve (geodesicVectorField g) (⟨p, v⟩ : TangentBundle I M) t).proj := by
  by_cases ht : t ∈ maximalGeodesicInterval g p v
  · rw [maximalGeodesic_of_mem ht]
    obtain ⟨J, ho, hc, h0, htJ, hγ⟩ := maximalGeodesicChosenCurve_spec g p v ht
    exact hγ.eqOn_maximalIntegralCurve ho hc h0 htJ
  · rw [maximalGeodesic_of_not_mem ht,
      maximalIntegralCurve_eq_of_not_mem
        (by rwa [← maximalGeodesicInterval_eq_maximalIntegralCurveInterval])]

/-- Equality with the native maximal geodesic for the identical metric and initial vector. -/
theorem maximalGeodesic_eq_native [I.Boundaryless] [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    maximalGeodesic g p v = TauCeti.Manifold.maximalGeodesic I M p v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  funext t
  rw [maximalGeodesic_eq_maximalIntegralCurve, geodesicVectorField_eq_geodesicSpray g,
    TauCeti.Manifold.maximalGeodesic_def]

end DifferentialGeometry.Geometry.Riemannian.Geodesic
