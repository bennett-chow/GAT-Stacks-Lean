import Continuation.SignatureGeodesicComparison.Initial

/-! Equality of the original maximal interval and the actual spray-flow interval. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
private theorem exists_Ioo_between {J : Set ℝ} (ho : IsOpen J) (hc : IsPreconnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ J := by
  obtain ⟨a, b, hsab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hs)
  obtain ⟨c, d, htcd, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
  refine ⟨min a c, max b d,
    ⟨(min_le_left _ _).trans_lt hsab.1, hsab.2.trans_le (le_max_left _ _)⟩,
    ⟨(min_le_right _ _).trans_lt htcd.1, htcd.2.trans_le (le_max_right _ _)⟩, ?_⟩
  intro r hr
  by_cases hrs : r < s
  · by_cases hrt : r < t
    · rcases min_lt_iff.mp hr.1 with h | h
      · exact hab ⟨h, hrs.trans hsab.2⟩
      · exact hcd ⟨h, hrt.trans htcd.2⟩
    · exact hc.Icc_subset ht hs ⟨le_of_not_gt hrt, hrs.le⟩
  · by_cases hrt : r ≤ t
    · exact hc.Icc_subset hs ht ⟨le_of_not_gt hrs, hrt⟩
    · rcases lt_max_iff.mp hr.2 with h | h
      · exact hab ⟨hsab.1.trans_le (le_of_not_gt hrs), h⟩
      · exact hcd ⟨htcd.1.trans (lt_of_not_ge hrt), h⟩

/-- The original open connected witness domain is exactly the native flow domain. -/
theorem maximalGeodesicInterval_eq_maximalIntegralCurveInterval
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    maximalGeodesicInterval g p v =
      maximalIntegralCurveInterval (geodesicVectorField g) (⟨p, v⟩ : TangentBundle I M) := by
  ext t
  constructor
  · rintro ⟨γ, J, ho, hc, h0, ht, f, hproj, hi, hf⟩
    obtain ⟨a, b, h0ab, htab, hab⟩ := exists_Ioo_between ho hc h0 ht
    exact ⟨f, a, b, hf.mono hab, hi, h0ab, htab⟩
  · rintro ⟨f, a, b, hf, hi, h0, ht⟩
    exact ⟨fun t => (f t).proj, Ioo a b, isOpen_Ioo, isPreconnected_Ioo, h0, ht,
      f, fun _ => rfl, hi, hf⟩

/-- Equality of the original maximal interval with that of the same metric's native geodesic. -/
theorem maximalGeodesicInterval_eq_geodesicInterval [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    maximalGeodesicInterval g p v = TauCeti.Manifold.geodesicInterval I M p v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [maximalGeodesicInterval_eq_maximalIntegralCurveInterval,
    geodesicVectorField_eq_geodesicSpray g,
    TauCeti.Manifold.maximalIntegralCurveInterval_geodesicSpray]

lemma hasGeodesicAt_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    HasGeodesicAt g p v 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change (0 : ℝ) ∈ maximalGeodesicInterval g p v
  rw [maximalGeodesicInterval_eq_geodesicInterval]
  exact TauCeti.Manifold.zero_mem_geodesicInterval

theorem zero_mem_maximalGeodesicInterval [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    (0 : ℝ) ∈ maximalGeodesicInterval g p v := hasGeodesicAt_zero g p v

theorem maximalGeodesicInterval_nonempty [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    (maximalGeodesicInterval g p v).Nonempty := ⟨0, zero_mem_maximalGeodesicInterval g p v⟩

/-- Any original geodesic witness agrees with the actual maximal flow on its domain. -/
theorem IsGeodesicOnWithInitial.eqOn_maximalIntegralCurve [I.Boundaryless]
    [T2Space (TangentBundle I M)]
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M} {J : Set ℝ}
    {p : M} {v : TangentSpace I p}
    (hγ : IsGeodesicOnWithInitial g γ J p v)
    (ho : IsOpen J) (hc : IsPreconnected J) (h0 : (0 : ℝ) ∈ J) :
    EqOn γ (fun t =>
      (maximalIntegralCurve (geodesicVectorField g) (⟨p, v⟩ : TangentBundle I M) t).proj) J := by
  obtain ⟨f, hproj, hi, hf⟩ := hγ
  intro t ht
  obtain ⟨a, b, h0ab, htab, hab⟩ := exists_Ioo_between ho hc h0 ht
  rw [← hproj t]
  exact congrArg TotalSpace.proj
    (((hf.mono hab).eqOn_maximalIntegralCurve
      ((contMDiff_geodesicVectorField g).of_le (by simp)) h0ab hi htab).symm)

end DifferentialGeometry.Geometry.Riemannian.Geodesic
