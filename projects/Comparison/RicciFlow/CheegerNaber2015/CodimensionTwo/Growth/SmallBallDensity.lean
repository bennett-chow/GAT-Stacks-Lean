import DifferentialGeometry.Geometry.Comparison.Volume.SmallRadius
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.SimplyConnected

/-! Dimension-only lower volume density below a scale uniform on compact subsets. -/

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

private theorem exists_ball_volume_lower_at_one_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal ((euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
        r ^ Module.finrank ℝ E) ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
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
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  obtain ⟨ρ, hρ, hsmall⟩ :=
    exists_ballVolume_euclidean_ratio g hEnorm p (1 / 2) (by norm_num) (by norm_num)
  let r := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have h := (hsmall hr (by dsimp [r]; linarith)).1
  rw [volume_unitBall_eq_ofReal_euclideanUnitBallVolume,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← ENNReal.ofReal_mul (by norm_num)] at h
  refine ⟨r, hr, ?_⟩
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

/-- A dimension-only positive constant appropriate for all sufficiently small
balls on each compact subset of a smooth Ricci-nonnegative manifold. -/
def compactBallDensityConstant (n : ℕ) : ℝ := (euclideanUnitBallVolume n / 2) / 4 ^ n

theorem compactBallDensityConstant_pos (n : ℕ) : 0 < compactBallDensityConstant n := by
  have h := euclideanUnitBallVolume_pos n
  dsimp [compactBallDensityConstant]; positivity

private theorem exists_ball_neighborhood_with_volume_density
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) (p : M) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ riemannianBallOf g p R, ∀ r : ℝ, 0 < r → r ≤ R →
      ENNReal.ofReal (compactBallDensityConstant (Module.finrank ℝ E) * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g y r) := by
  let n := Module.finrank ℝ E
  obtain ⟨R, hR, hvol⟩ := exists_ball_volume_lower_at_one_radius g hg p
  refine ⟨R, hR, ?_⟩
  intro y hy r hr hrR
  have hsub : riemannianBallOf g p R ⊆ riemannianBallOf g y (2 * R) := by
    intro z hz
    change riemannianEDistOf g p y < ENNReal.ofReal R at hy
    change riemannianEDistOf g p z < ENNReal.ofReal R at hz
    change riemannianEDistOf g y z < ENNReal.ofReal (2 * R)
    rw [riemannianEDistOf_comm] at hy
    exact (riemannianEDistOf_triangle g y p z).trans_lt ((ENNReal.add_lt_add hy hz).trans_eq
      (by rw [← ENNReal.ofReal_add hR.le hR.le, two_mul]))
  have hbg := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hg y (q := 0)
    (by norm_num) hr (show r ≤ 2 * R by linarith)
    (fun z _ v => by simpa using hRic z v)
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at hbg
  have hlow := mul_le_mul' (le_refl (ENNReal.ofReal ((r / (2 * (2 * R))) ^ n)))
    (hvol.trans (measure_mono hsub))
  rw [← ENNReal.ofReal_mul (by positivity)] at hlow
  have he : (r / (2 * (2 * R))) ^ n * (euclideanUnitBallVolume n / 2 * R ^ n) =
      compactBallDensityConstant n * r ^ n := by
    dsimp [compactBallDensityConstant]
    rw [div_pow, show (2 : ℝ) * (2 * R) = 4 * R by ring, mul_pow]
    field_simp
  exact he ▸ hlow.trans hbg

/-- On each compact set the same dimension-only Euclidean density lower
bound holds at all centers below a single positive scale. -/
theorem exists_uniform_small_ball_volume_lower_on_compact
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) {K : Set M} (hK : IsCompact K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ENNReal.ofReal (compactBallDensityConstant (Module.finrank ℝ E) * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g z r) := by
  classical
  choose R hR hlow using fun z : K => exists_ball_neighborhood_with_volume_density g hg hRic z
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
