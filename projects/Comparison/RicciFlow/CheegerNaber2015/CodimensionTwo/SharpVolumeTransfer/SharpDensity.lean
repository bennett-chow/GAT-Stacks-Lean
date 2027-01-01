import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmallBallDensity

/-! Smooth small-ball volume has the sharp Euclidean lower density uniformly on compacts. -/
noncomputable section
open Manifold Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Tensor0SBundle Integral.Measure Geometry.Riemannian Geometry.Riemannian.Exponential
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_radius_with_volume_density_lt_euclidean
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M)
    {c : ℝ} (hc : 0 < c) (hcω : c < euclideanUnitBallVolume (Module.finrank ℝ E)) :
    ∃ R : ℝ, 0 < R ∧ ENNReal.ofReal (c * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p R) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let (x : M) : NormedAddCommGroup (TangentSpace I x) :=
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let (x : M) : InnerProductSpace ℝ (TangentSpace I x) :=
    .ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hN : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  let unitVol := euclideanUnitBallVolume (Module.finrank ℝ E)
  have hω : 0 < unitVol := euclideanUnitBallVolume_pos _
  let ε := 1 - c / unitVol
  have hcω' : c / unitVol < 1 := (div_lt_one hω).mpr hcω
  have hε : 0 < ε := sub_pos.mpr hcω'
  have hε1 : ε < 1 := sub_lt_self 1 (div_pos hc hω)
  obtain ⟨ρ, hρ, hsmall⟩ := exists_ballVolume_euclidean_ratio g hN p ε hε hε1
  let R := ρ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have h := (hsmall hR (by dsimp [R]; linarith)).1
  rw [volume_unitBall_eq_ofReal_euclideanUnitBallVolume, ← ENNReal.ofReal_mul (pow_nonneg hR.le _),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hε1.le)] at h
  have he : (1 - ε) * (R ^ Module.finrank ℝ E * unitVol) = c * R ^ Module.finrank ℝ E := by
    dsimp only [ε]; field_simp; ring
  rw [show (1 - ε) * (R ^ Module.finrank ℝ E * euclideanUnitBallVolume _) = _ from he] at h
  exact ⟨R, hR, h⟩

private theorem exists_neighborhood_with_sharp_volume_density
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0)
    (p : M) {c : ℝ} (hc : 0 < c) (hcω : c < euclideanUnitBallVolume (Module.finrank ℝ E)) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ riemannianBallOf g p η, ∀ r : ℝ, 0 < r → r ≤ η →
      ENNReal.ofReal (c * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  have hlim : Tendsto (fun t : ℝ => c * (1 + t) ^ n) (𝓝[>] 0) (𝓝 c) := by
    have h : Continuous (fun t : ℝ => c * (1 + t) ^ n) := by fun_prop
    simpa only [add_zero, one_pow, mul_one] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨θ, hθ, hθω⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 from self_mem_nhdsWithin).and
    (hlim.eventually_lt_const hcω)).exists
  have ht : 0 < θ := hθ
  obtain ⟨R, hR, hV⟩ := exists_radius_with_volume_density_lt_euclidean g hg p
    (show 0 < c * (1 + θ) ^ n by positivity) hθω
  let η := θ * R
  have hη : 0 < η := mul_pos ht hR
  refine ⟨η, hη, ?_⟩
  intro x hx r hr hrη
  have hS : riemannianBallOf g p R ⊆ riemannianBallOf g x (η + R) := by
    intro y hy
    change riemannianEDistOf g p x < ENNReal.ofReal η at hx
    change riemannianEDistOf g p y < ENNReal.ofReal R at hy
    change riemannianEDistOf g x y < ENNReal.ofReal (η + R)
    rw [riemannianEDistOf_comm] at hx
    rw [ENNReal.ofReal_add hη.le hR.le]
    exact (riemannianEDistOf_triangle g x p y).trans_lt (ENNReal.add_lt_add hx hy)
  have hB := riemannianBallOf_volume_ratio_ge_of_ricci_nonneg g hg x hr
    (show r ≤ η + R by linarith) (fun y _ v => by simpa using hRic y v)
  have h := (mul_le_mul' (le_refl (ENNReal.ofReal ((r / (η + R)) ^ n)))
    (hV.trans (measure_mono hS))).trans hB
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  have he : (r / (η + R)) ^ n * (c * (1 + θ) ^ n * R ^ n) = c * r ^ n := by
    rw [show η + R = (1 + θ) * R by dsimp [η]; ring, div_pow, mul_pow]
    field_simp [ne_of_gt (show 0 < 1 + θ by positivity)]
  rwa [he] at h

/-- Every coefficient strictly below the Euclidean density bounds small volumes at all
centers of an arbitrary compact set, at a single common positive scale. -/
theorem exists_uniform_small_ball_volume_lower_of_lt_euclidean
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) {K : Set M} (hK : IsCompact K)
    {c : ℝ} (hc : 0 < c) (hcω : c < euclideanUnitBallVolume (Module.finrank ℝ E)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ENNReal.ofReal (c * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g z r) := by
  classical
  choose R hR hlow using fun z : K =>
    exists_neighborhood_with_sharp_volume_density g hg hRic z hc hcω
  let U (z : K) := riemannianBallOf g z (R z)
  have hopen (z : K) : IsOpen (U z) :=
    isOpen_lt (continuous_riemannianEDist g (z : M)) continuous_const
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hopen (by
    intro z hz; refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    change riemannianEDistOf g z z < _; rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (hR _))
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ z : S, r < R z := eventually_all.mpr fun z =>
    eventually_lt_nhds (hR z)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hρR⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ρ, hρ, ?_⟩
  intro z hz r hr hrρ
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hS hz)
  exact hlow i z hzi r hr (hrρ.trans (hρR ⟨i, hi⟩).le)

end DifferentialGeometry
