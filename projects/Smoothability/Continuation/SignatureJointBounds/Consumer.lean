import Continuation.SignatureJointBounds.All
import Continuation.DiracGaussianDecay.PhasePositivity
/-! Uniform compact-family residual bounds for the actual common-chart signature parametrix. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- The actual four-dimensional, order-six parametrix has a uniform squared-residual t^8 bound.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet)
    (hdim : Module.finrank ℝ E = 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∩ f.baseSet ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧
        (∀ z ∈ χ.source, χ z = (z.1, Φ z.1 z.2)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target ∧
        (S ×ˢ Metric.closedBall 0 r ⊆ χ.source) ∧
        (∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ q ∈ χ.target, q.2 ∈ f.baseSet) ∧
        (∀ x ∈ S, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) ∧
        (∀ z ∈ χ.source, 0 < normalizedParamDensity g (Φ z.1) z.2) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z => normalizedParamDensity g (Φ z.1) z.2) χ.source ∧
        (∀ x ∈ S, normalizedParamDensity g (Φ x) 0 = 1) ∧
        ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
            (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
          ContMDiffOn ((I.prod I).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
            (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun z => (⟨z.1.2, T z.1.1 z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (χ.target ×ˢ univ) ∧
          (∀ x ∈ S, ∀ᶠ q in 𝓝 x, ∀ a,
            T x q a = radialTransportAlternatingSection g x (f.symmL ℝ x a) q) ∧
          (∀ n : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
            (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
              (⟨z.2, bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1.1)
                (fun q => (χ.symm (z.1.1, q)).2) (normalizedParamDensity g (Φ z.1.1))
                (T z.1.1) z.1.2 n z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
                  (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
            {z | (z.1.1, z.2) ∈ χ.target}) ∧
          (∀ x ∈ S, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ q in 𝓝 x,
            bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
              (normalizedParamDensity g (Φ x)) (T x) a n q =
            radialHeatCoefficientSection g x n (f.symmL ℝ x a) q) ∧
          (∀ x ∈ S, IsNormalDomain I M x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))) ∧
          ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞
            (fun q : M × M => normalPhase q.1 ((e.symmL ℝ q.1) '' Metric.ball 0 (2 * r)) q.2)
            χ.target ∧
          ∀ K : Set (M × M), IsCompact K → K ⊆ χ.target → ∀ R : ℝ,
            ∃ A ≥ 0, ∀ z ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ R → ∀ t > 0,
              let φ := normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r))
              let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1) (fun y => (χ.symm (z.1, y)).2)
                (normalizedParamDensity g (Φ z.1)) (T z.1) a
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C 6
              let v := deriv (fun s => P s z.2) t -
                (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) z.2 -
                  metricTwoFormCurvaturePotential g z.2 (P t z.2))
              (twoFormMetricData g z.2).inner v v ≤
                A * t ^ 8 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, -⟩ :=
    exists_joint_radial_twoForm_heat_parametrix_bound g e f hc hcf
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, ?_⟩
  intro K hK hsub R
  obtain ⟨A, hA, hA_bound⟩ := hbound K hK hsub R 6
  refine ⟨A, hA, fun z hz a ha t ht => ?_⟩
  have h := hA_bound z hz a ha t ht
  dsimp only at h ⊢
  rw [hdim] at h ⊢
  norm_num only [Nat.cast_ofNat] at h
  rw [show t ^ (8 : ℝ) = t ^ (8 : ℕ) from Real.rpow_natCast t 8] at h
  have hφ := normalPhase_nonneg z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r)) z.2
  have he : Real.exp (-normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r)) z.2 / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hφ) ht.le)
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hA (pow_nonneg ht.le 8)) he)

end IndexTheory

namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- Weighted energy along a curve on an arbitrary set, including tensor degree zero.
example (g : SmoothRiemannianMetric I M) {k : ℕ} {b : ℝ → M}
    {A B : ∀ t, Tensor0SSpace k I (b t)} {U : Set ℝ} {m : WithTop ℕ∞} [ENat.LEInfty m]
    {f : ℝ → ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m f U)
    (hA : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun t => TotalSpace.mk' (Tensor0SModel k ℝ E) (b t) (A t)) U)
    (hB : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) m
      (fun t => TotalSpace.mk' (Tensor0SModel k ℝ E) (b t) (B t)) U) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m
      (fun t => inner0S g (b t) k (f t • A t + B t) (f t • A t + B t)) U := by
  have h := (hf.smul_totalSpace hA).add_bundle hB
  exact contMDiffOn_inner0S_bundle g h h

end DifferentialGeometry.Tensor0SBundle

namespace IndexTheory
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- Compact families separated from the actual center have decay of every real order.
example (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (p : M) (W : Set (TangentSpace I p)) (N : ℕ) (b T : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p W →
    (∀ z ∈ C, z.2 ∈ riemannianExp I M p '' W ∧ z.2 ≠ p) →
    ∃ A ≥ 0, ∀ z ∈ C, ∀ t ∈ Ioc 0 T,
      let v := (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-normalPhase p W z.2 / (2 * t))) * t ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (σ z.1) z.2 -
          metricTwoFormCurvaturePotential g z.2 (σ z.1 z.2))
      (twoFormMetricData g z.2).inner v v ≤
        A * t ^ b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hW hsep
  have hφ : ContinuousOn (fun z : P × M => normalPhase p W z.2) C :=
    (contMDiffOn_normalPhase hW).continuousOn.comp continuousOn_snd
      (fun z hz => (hsep z hz).1)
  have hpos : ∀ z ∈ C, 0 < normalPhase p W z.2 :=
    fun z hz => (normalPhase_pos_iff hW (hsep z hz).1).mpr (hsep z hz).2
  exact exists_compact_bound_twoForm_gaussian_source_offDiagonal g hU hσ hC hCU
    (fun _ => normalPhase p W) hφ hpos N b T

end IndexTheory
