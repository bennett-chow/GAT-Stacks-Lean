/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CurveSectionCapacity

/-! # Native scalar H1 admission from actual section geometry and potential limits -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open GlobalHermitianSectionCapacity
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology NNReal InnerProductSpace
namespace ComplexManifold.PositiveDimensionScalarDomain
universe uE uM uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 1200000 in
-- The curve endpoint and the existing higher-dimensional construction retain native H1 data.
/-- Every positive complex dimension admits bounded intrinsic Lipschitz data
in the original native scalar H1 domain with a uniform norm bound. -/
theorem exists_uniform_terminal_scalar_domain
    {k : ℕ} (hd : Module.finrank ℂ E = k + 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : IsClosedReal11 A₀) (hA₁ : IsClosedReal11 A₁)
    (τ : ℝ) (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := E) (V := V)) (U : TopologicalSpace.Opens M)
    (hU : regular σ = (U : Set M)) :
    ∃ Q : ℝ, And (0 < Q) (∀ t ∈ Icc 0 τ,
      ∀ Φ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯,
      ∀ G₀ : SmoothRiemannianMetric 𝓘(ℝ, E) U,
      (∀ x v w, G₀.inner x (J x v) (J x w) = G₀.inner x v w) →
      canonicalFundamentalForm G₀ =
        (1 - t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₀ +
        (t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₁ +
        manifoldDdc J Φ Φ.contMDiff →
      ∀ ε : ℕ → ℝ, (∀ j, ε j ∈ Icc (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∀ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ S : ℕ → Form E M 2,
      (∀ j, S j = (1 - t / τ) • A₀ + (t / τ) • A₁ +
        ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff) →
      (∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v]) →
      (∀ L : Set U, IsCompact L →
        TendstoUniformlyOn (fun j (x : U) => φ j (x : M)) (Φ : U → ℝ) atTop L) →
      let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
      ∀ u : U → ℝ, ∀ L B : ℝ≥0,
      (∀ x y, edist (u x) (u y) ≤ (L : ENNReal) * riemannianEDistOf G₀ x y) →
      (∀ x, ‖u x‖₊ ≤ B) →
      And (HasWeakRiemannianGradLp G₀ u (fun x => gradFun G₀ u x))
      (∃ hu : MemLp u 2 (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀),
        And (MemLp (fun x => Real.sqrt (G₀.inner x (gradFun G₀ u x) (gradFun G₀ u x)))
          2 (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀))
        (And (∀ᵐ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) U G₀,
          Real.sqrt (G₀.inner x (gradFun G₀ u x) (gradFun G₀ u x)) ≤ (L : ℝ))
        (And (Integrable (fun x => G₀.inner x (gradFun G₀ u x) (gradFun G₀ u x))
          (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀))
        (∃ (v : ℕ → U → ℝ)
          (hv : ∀ m, And (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (v m)) (HasCompactSupport (v m))),
          And (Tendsto (fun m => eLpNorm (fun x => v m x - u x) 2
            (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀)) atTop (𝓝 0))
          (And (Tendsto (fun m => eLpNorm (fun x => Real.sqrt
            (G₀.inner x (gradFun G₀ (v m) x - gradFun G₀ u x)
              (gradFun G₀ (v m) x - gradFun G₀ u x))) 2
            (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀)) atTop (𝓝 0))
          (∃! a : TensorH1Compl G₀ 0 0,
            And (scalarH1ToL2 G₀ a = hu.toLp u)
            (And (Tendsto (fun m => smoothToTensorH1Compl G₀ 0 0
              ⟨SmoothCcTensor.ofScalar G₀ (v m) (hv m).1 (hv m).2⟩) atTop (𝓝 a))
            (And (‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
              ∫ x, G₀.inner x (gradFun G₀ u x) (gradFun G₀ u x)
                ∂riemannianVolumeMeasure 𝓘(ℝ, E) U G₀)
              (‖a‖ ^ 2 ≤ ((B : ℝ) ^ 2 + (L : ℝ) ^ 2) * Q)))))))))) := by
  cases k with
  | zero =>
    obtain ⟨Q, hQ, hvol⟩ := TerminalPhysicalVolume.exists_uniform_terminal_volume
      (k := 0) hd g hg hB A₀ A₁ hA₀ hA₁ τ
    obtain ⟨C, K, hK, hχ, hχlim, hχbound⟩ :=
      CurveSectionCapacity.exists_profile_with_metric_independent_energy
        hd g hg hB h hh σ U hU
    refine ⟨Q, hQ, ?_⟩
    intro t ht Φ G₀ hG₀ hform ε hε hεlim φ S hSdef hSp hconv
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) U G₀
    obtain ⟨hvQ, hfinite⟩ := hvol t ht U Φ G₀ hG₀ hform ε hε hεlim φ S hSdef hSp hconv
    let : IsFiniteMeasure μ := hfinite
    let χ : ℕ → U → ℝ := fun m x => ConvexHermitianCutoffs.profile h σ C m x
    have hc (m : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (χ m) :=
      (hχ m).1.comp contMDiff_subtype_val
    have he (m : ℕ) := hχbound G₀ hG₀ m
    have hdecay : Tendsto (fun m => ∫ x, G₀.inner x (gradFun G₀ (χ m) x)
        (gradFun G₀ (χ m) x) ∂μ) atTop (𝓝 0) := by
      refine squeeze_zero (fun m => ?_) (fun m => (he m).2) ?_
      · exact integral_nonneg (fun x => metric_inner_self_nonneg G₀ x _)
      · simpa only [mul_one_div, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    dsimp only
    intro u L B hLip hub
    obtain ⟨hweak, hu, hgrad, hgradbound, hi, v, hv, hs, hgconv, a, ha, huniq⟩ :=
      intrinsic_lipschitz_exists_unique_tensorH1_of_ae_cutoffs G₀ hLip hub χ hc
        (fun m => (hχ m).2.2) (fun m x => (hχ m).2.1 x) (ae_of_all _ hχlim) hdecay
    have hmeasure : μ.real Set.univ ≤ Q := by
      have h := ENNReal.toReal_mono (by simp) hvQ
      simpa only [Measure.real, ENNReal.toReal_ofReal hQ.le] using h
    have huL2 : ‖hu.toLp u‖ ^ 2 ≤ μ.real Set.univ * (B : ℝ) ^ 2 := by
      calc
        ‖hu.toLp u‖ ^ 2 = ∫ x, (hu.toLp u x) ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rfl
        _ = ∫ x, (u x) ^ 2 ∂μ := integral_congr_ae
          (hu.coeFn_toLp.mono fun _ hx => congrArg (fun z : ℝ => z ^ 2) hx)
        _ ≤ ∫ _x : U, (B : ℝ) ^ 2 ∂μ :=
          integral_mono hu.integrable_sq (integrable_const _) (fun x => by
            have hb : |u x| ≤ (B : ℝ) := by
              simpa only [← Real.norm_eq_abs] using (show ‖u x‖ ≤ (B : ℝ) from by
                exact_mod_cast hub x)
            nlinarith [sq_abs (u x), abs_nonneg (u x), B.coe_nonneg])
        _ = _ := by rw [integral_const, smul_eq_mul]
    have henergy : (∫ x, G₀.inner x (gradFun G₀ u x) (gradFun G₀ u x) ∂μ) ≤
        μ.real Set.univ * (L : ℝ) ^ 2 := by
      calc
        _ ≤ ∫ _x : U, (L : ℝ) ^ 2 ∂μ := by
          apply integral_mono_ae hi (integrable_const _)
          filter_upwards [hgradbound] with x hx
          have hsq := Real.sq_sqrt (metric_inner_self_nonneg G₀ x (gradFun G₀ u x))
          nlinarith [Real.sqrt_nonneg (G₀.inner x (gradFun G₀ u x) (gradFun G₀ u x)),
            L.coe_nonneg]
        _ = _ := by rw [integral_const, smul_eq_mul]
    refine ⟨hweak, hu, hgrad, hgradbound, hi, v, hv, hs, hgconv,
      a, ⟨ha.1, ha.2.1, ha.2.2, ?_⟩, ?_⟩
    · calc
        ‖a‖ ^ 2 ≤ μ.real Set.univ * ((B : ℝ) ^ 2 + (L : ℝ) ^ 2) := by
          rw [ha.2.2, mul_add]
          exact add_le_add huL2 henergy
        _ ≤ ((B : ℝ) ^ 2 + (L : ℝ) ^ 2) * Q := by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmeasure
            (add_nonneg (sq_nonneg (B : ℝ)) (sq_nonneg (L : ℝ)))
    · intro b hb
      exact huniq b ⟨hb.1, hb.2.1, hb.2.2.1⟩
  | succ k =>
    exact SectionTerminalScalarDomain.exists_uniform_terminal_scalar_domain
      (k := k) (by simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hd)
      g hg hB A₀ A₁ hA₀ hA₁ τ h hh σ U hU

end ComplexManifold.PositiveDimensionScalarDomain
