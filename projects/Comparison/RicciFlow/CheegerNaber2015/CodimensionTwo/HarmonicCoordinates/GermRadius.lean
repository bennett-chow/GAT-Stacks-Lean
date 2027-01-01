import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.CoefficientOscillation
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius

/-! A smooth normalized harmonic coordinate germ yields a positive elliptic harmonic radius. -/

noncomputable section
open Manifold Bundle Set Metric Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.HarmonicRadius
open Geometry.Operator Geometry.Connection
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smooth_coefficient_on_source (g : SmoothRiemannianMetric (𝓡 n) M)
    (φ : OpenPartialHomeomorph (Coordinates n) M)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source) (i j : Fin n) :
    ContDiffOn ℝ ∞ (coefficient g φ i j) φ.source := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Coordinates n) (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hs (a : Fin n) := Geometry.contMDiffOn_source_partial φ.open_source hφ
    (m := ∞) le_rfl (EuclideanSpace.single a (1 : ℝ))
  exact contMDiffOn_iff_contDiffOn.mp ((hs i).inner_bundle (hs j))

/-- The entrywise suprema and the additional quadratic-form ellipticity constants
of the harmonic radius hold on a sufficiently small ball in any smooth harmonic
coordinate system whose central metric is the identity. -/
theorem exists_ellipticChart_of_normalized_harmonic_germ
    (g : SmoothRiemannianMetric (𝓡 n) M) (φ : OpenPartialHomeomorph (Coordinates n) M)
    (h0 : 0 ∈ φ.source) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source)
    (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target)
    (hh : ∀ i : Fin n, ∀ z ∈ φ.target, laplacian (LeviCivita g) g (fun y => φ.symm y i) z = 0)
    (hcenter : ∀ i j, coefficient g φ i j 0 = if i = j then 1 else 0) :
    ∃ r : ℝ, IsEllipticChart g (1 / 2) 2 (φ 0) r φ := by
  let c := coefficient g φ
  let D (i j k : Fin n) (z : Coordinates n) :=
    fderiv ℝ (c i j) z (EuclideanSpace.single k 1)
  have hcd (i j) := smooth_coefficient_on_source g φ hφ i j
  have hc (i j) : ContinuousAt (c i j) 0 :=
    (hcd i j).continuousOn.continuousAt (φ.open_source.mem_nhds h0)
  have hD (i j k) : ContinuousAt (D i j k) 0 := by
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen φ.open_source).mp (hcd i j)
    exact (hd.2.continuousOn.continuousAt (φ.open_source.mem_nhds h0)).clm_apply continuousAt_const
  let τ : ℝ := 1 / (2000 * ((n : ℝ) + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 / 2000 := by
    dsimp [τ]; apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  have hτ₂ : τ ≤ 1 / (1000 * ((n : ℝ) + 1)) := by
    dsimp [τ]; apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Nat.cast_nonneg n (α := ℝ)]
  let F (t : Fin n × Fin n × Fin n) := |D t.1 t.2.1 t.2.2 0|
  obtain ⟨K₀, hK₀⟩ := (finite_range F).bddAbove
  let K := |K₀| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hcnear : ∀ᶠ z in 𝓝 0, ∀ i j, |c i j z - if i = j then 1 else 0| < τ := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    apply ((hc i j).sub continuousAt_const).abs.eventually_lt_const
    change |coefficient g φ i j 0 - if i = j then 1 else 0| < τ
    simpa only [hcenter, sub_self, abs_zero] using hτ
  have hdnear : ∀ᶠ z in 𝓝 0, ∀ i j k, |D i j k z| < K := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
    apply eventually_all.mpr; intro k
    apply (hD i j k).abs.eventually_lt_const
    have ht : F (i, j, k) ≤ K₀ := hK₀ (mem_range_self _)
    dsimp [F] at ht; dsimp [K]; linarith [le_abs_self K₀]
  have hnear : ∀ᶠ z in 𝓝 0, z ∈ φ.source ∧
      (∀ i j, |c i j z - if i = j then 1 else 0| < τ) ∧ ∀ i j k, |D i j k z| < K :=
    Filter.Eventually.and (φ.open_source.mem_nhds h0) (hcnear.and hdnear)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let r := min R ((1 / 2000) / K)
  have hr : 0 < r := lt_min hR (by positivity)
  have hRK : r * K ≤ 1 / 2000 := (le_div_iff₀ hK).mp (min_le_right ..)
  have hs := (ball_subset_ball (min_le_left R ((1 / 2000) / K))).trans hball
  have he (z : Coordinates n) (hz : z ∈ ball 0 r) := hs hz
  have hsource : ball 0 r ⊆ φ.source := fun z hz => (he z hz).1
  have himage : φ '' ball 0 r ⊆ φ.target := image_subset_iff.mpr fun z hz =>
    φ.map_source (hsource hz)
  refine ⟨r, IsChart.elliptic_of_normalized_entries ?_ (fun z hz i j =>
    ((he z hz).2.1 i j).le.trans hτ₂)⟩
  refine ⟨hr, hsource, rfl, hφ.mono hsource, hψ.mono himage, fun i z hz => hh i z (himage hz), ?_⟩
  intro i j k
  have h₁ : uniformNormOn (ball 0 r) (fun z => c i j z - if i = j then 1 else 0) ≤
      ENNReal.ofReal τ :=
    iSup_le fun z => ENNReal.ofReal_le_ofReal ((he z z.property).2.1 i j).le
  have h₂ : uniformNormOn (ball 0 r) (D i j k) ≤ ENNReal.ofReal K :=
    iSup_le fun z => ENNReal.ofReal_le_ofReal ((he z z.property).2.2 i j k).le
  apply (add_le_add h₁ (mul_le_mul' (le_refl (ENNReal.ofReal r)) h₂)).trans
  rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add hτ.le (mul_nonneg hr.le hK.le)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end DifferentialGeometry.HarmonicRadius
