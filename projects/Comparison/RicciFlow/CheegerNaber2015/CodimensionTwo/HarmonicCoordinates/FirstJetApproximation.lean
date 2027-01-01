import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicCoordinates.ReplacementJet

/-! Harmonic approximation of the first derivative of a smooth Poisson jet. -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.L2
  Geometry.Riemannian.BonnetMyers
universe u
local notation "Euc" n => EuclideanSpace ℝ (Fin n)

private theorem exists_small_poisson_radius {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < a ∧ 4 * r ≤ b ∧ r ^ 2 * c ≤ 1 ∧ r ^ 2 * e ≤ 1 := by
  have h₁ : ∀ᶠ r : ℝ in 𝓝 0, 2 * r < a :=
    (show Continuous (fun r : ℝ => 2 * r) by fun_prop).continuousAt.eventually_lt_const
      (by simpa)
  have h₂ : ∀ᶠ r : ℝ in 𝓝 0, 4 * r < b :=
    (show Continuous (fun r : ℝ => 4 * r) by fun_prop).continuousAt.eventually_lt_const
      (by simpa)
  have h₃ (t : ℝ) : ∀ᶠ r : ℝ in 𝓝 0, r ^ 2 * t < 1 :=
    (show Continuous (fun r : ℝ => r ^ 2 * t) by fun_prop).continuousAt.eventually_lt_const
      (by norm_num)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨r, hr, h⟩ := (hpos.and
    ((h₁.and (h₂.and ((h₃ c).and (h₃ e)))).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0 ∧ _).exists
  exact ⟨r, hr, h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
  [SigmaCompactSpace M] [ConnectedSpace M]

omit [T2Space (TangentBundle (𝓡 n) M)] in
private theorem exists_point_positive_riemannian_dist (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) :
    ∃ y : M, 0 < (riemannianEDistOf g p y).toReal := by
  let : NeZero n := ⟨by omega⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let χ := chartAt (Euc n) p
  have hpχ : p ∈ χ.source := mem_chart_source (Euc n) p
  have hp : χ p ∈ χ.target := χ.map_source hpχ
  have hne_v : ∀ᶠ v in 𝓝[≠] (χ p), v ∈ ({χ p} : Set (Euc n))ᶜ := self_mem_nhdsWithin
  obtain ⟨v, hv, hvχ⟩ := (hne_v.and
    (nhdsWithin_le_nhds (χ.open_target.mem_nhds hp)) :
      ∀ᶠ v in 𝓝[≠] (χ p), v ∈ ({χ p} : Set (Euc n))ᶜ ∧ v ∈ χ.target).exists
  have hne : p ≠ χ.symm v := by
    intro h
    apply hv
    simpa only [mem_singleton_iff, ← h] using (χ.right_inv hvχ).symm
  refine ⟨χ.symm v, ?_⟩
  change 0 < (edist p (χ.symm v)).toReal
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  exact lt_of_le_of_ne dist_nonneg (fun he =>
    hne ((Metric.inseparable_iff.mpr he.symm).eq))

/-- Any compact smooth function with vanishing Laplacian at the center admits
local harmonic functions with arbitrarily close first derivative there. -/
theorem exists_local_harmonic_approximation_of_laplacian_eq_zero (hn : 2 ≤ n)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M)
    {q : ℝ} (hq : 0 ≤ q) (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ) * q ^ 2))
    (f : compactlySupportedSmoothFunctions (𝓡 n) M)
    (hjet : laplacian (LeviCivita g) g f.val p = 0) {η : ℝ} (hη : 0 < η) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ b : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ b U ∧
      (∀ z ∈ U, laplacian (LeviCivita g) g b z = 0) ∧
      Real.sqrt (normGradSqFun g (fun z => f.val z - b z) p) < η := by
  obtain ⟨C, hC, hrep⟩ := exists_harmonic_replacement_with_first_jet_bound.{u} n hn
  have hf : HasCompactSupport (f.val : M → ℝ) := f.property
  obtain ⟨A₀, hA₀⟩ := hf.exists_bound_of_continuousOn f.val.contMDiff.continuous.continuousOn
  let A := |A₀| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hfA (x : M) : |f.val x| ≤ A := by
    by_cases hx : x ∈ tsupport (f.val : M → ℝ)
    · exact (Real.norm_eq_abs _ ▸ hA₀ x hx).trans (by dsimp [A]; linarith [le_abs_self A₀])
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact hA.le
  let s := η / (4 * (C + 1))
  let d := s ^ 2 / (2 * A)
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hsmall : C * Real.sqrt (s ^ 2 + 2 * A * d) < η := by
    have he : 2 * A * d = s ^ 2 := mul_div_cancel₀ _ (by positivity)
    have hle : Real.sqrt (s ^ 2 + 2 * A * d) ≤ 2 * s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * s)]
      apply Real.sqrt_le_sqrt; rw [he]; nlinarith [sq_nonneg s]
    have hmul : s * (4 * (C + 1)) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hle hC.le, hmul, hs, mul_pos hC hs]
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let F := laplacian (LeviCivita g) g f.val
  have hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F := contMDiff_laplacian_leviCivita g f.val.contMDiff
  let G := fun z => Real.sqrt (normGradSqFun g F z)
  have hG : Continuous G := Real.continuous_sqrt.comp (normGradSqFun_contMDiff g hF).continuous
  let B := G p + 1
  have hB : 0 ≤ B := by dsimp [B, G]; positivity
  have hF' : ∀ᶠ z in 𝓝 p, |F z| < d :=
    hF.continuous.abs.continuousAt.eventually_lt_const (by
      change |laplacian (LeviCivita g) g f.val p| < d; rwa [hjet, abs_zero])
  have hG' : ∀ᶠ z in 𝓝 p, G z < B := hG.continuousAt.eventually_lt_const (by dsimp [B]; linarith)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hF'.and hG')
  obtain ⟨y, hy⟩ := exists_point_positive_riemannian_dist hn g p
  obtain ⟨r, hr, hra, hry, h₁, h₂⟩ := exists_small_poisson_radius
    (c := q ^ 2) (e := ((n - 1 : ℕ) : ℝ) * q ^ 2 + B / s) ha hy
  let U := riemannianBallOf g p (2 * r)
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have ht (z) (hz : z ∈ U) : |F z| < d ∧ G z < B := by
    apply hball
    change edist p z < ENNReal.ofReal (2 * r) at hz
    rw [edist_dist, dist_comm p z, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hz
    exact hz.trans hra
  obtain ⟨b, hb, hh, hclose⟩ := hrep M g hg p y f hA.le hfA hq hRic hr hry hB hs hd.le
    h₁ h₂ (fun z hz => (ht z hz).1.le) (fun z hz => (ht z hz).2.le)
  refine ⟨U, hU, ?_, b, hb, hh, hclose.trans_lt hsmall⟩
  change edist p p < ENNReal.ofReal (2 * r)
  rw [edist_self]; exact ENNReal.ofReal_pos.mpr (by positivity)

end DifferentialGeometry
