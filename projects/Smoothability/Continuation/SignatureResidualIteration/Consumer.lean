import Continuation.SignatureResidualIteration.All
import Continuation.DiracNormalPhase.Gradient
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
private theorem phase_inner (g : SmoothRiemannianMetric I M) (p : M)
    (W : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p W → ∀ q ∈ riemannianExp I M p '' W,
      g.inner q (mgradient I (normalPhase p W) q) (mgradient I (normalPhase p W) q) =
        2 * normalPhase p W q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hW q hq
  change inner ℝ (mgradient I (normalPhase p W) q) (mgradient I (normalPhase p W) q) = _
  rw [real_inner_self_eq_norm_sq]
  exact norm_mgradient_normalPhase_sq hW hq

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- The actual order-six parametrix in dimension four has squared residual bounds t^8, t^4, 1.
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
            ∃ A ≥ 0, ∀ z ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ R →
            ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ 2,
              let φ := normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r))
              let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1) (fun y => (χ.symm (z.1, y)).2)
                (normalizedParamDensity g (Φ z.1)) (T z.1) a
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C 6
              let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
                metricTwoFormCurvaturePotential g x (ψ x)
              let v := ((L^[j]) (fun x => deriv (fun s => P s x) t - L (P t) x)) z.2
              (twoFormMetricData g z.2).inner v v ≤
                A * t ^ (8 - 4 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hbound, -⟩ :=
    exists_joint_radial_twoForm_heat_parametrix_iterate_bound g e f hc hcf
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, ?_⟩
  intro K hK hsub R
  obtain ⟨A, hA, hA_bound⟩ := hbound K hK hsub R 1 6 2
  refine ⟨A, hA, fun z hz a ha t ht j hj => ?_⟩
  have h := hA_bound z hz a ha t ht j hj
  dsimp only at h ⊢
  rw [hdim] at h ⊢
  norm_num only [Nat.cast_ofNat] at h
  have hp : t ^ (8 - 4 * (j : ℝ)) = t ^ (8 - 4 * j) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub (show 4 * j ≤ 8 by omega)]
    push_cast
    rfl
  rw [hp] at h
  have hφ := normalPhase_nonneg z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r)) z.2
  have he : Real.exp (-normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r)) z.2 / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hφ) ht.1.le)
  exact h.trans (mul_le_of_le_one_right (mul_nonneg hA (pow_nonneg ht.1.le (8 - 4 * j))) he)


-- Even the full order-zero residual, with no transport premise, has rapid graph decay.
example (g : SmoothRiemannianMetric I M) (p : M) (W : Set (TangentSpace I p))
    (hdim : Module.finrank ℝ E = 4) (b : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p W → ∀ K : Set M, IsCompact K →
    K ⊆ riemannianExp I M p '' W → (∀ q ∈ K, q ≠ p) →
    ∀ σ : ℝ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2))
        (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) →
      let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      ∃ A ≥ 0, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q ∈ K, ∀ j ≤ 2,
        let Q := bundleGaussianPolynomial 4 (normalPhase p W) (fun _ => σ t) 0
        let v := ((L^[j]) (fun x => deriv (fun u => Q u x) t - L (Q t) x)) q
        (twoFormMetricData g q).inner v v ≤ A * t ^ b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hW K hK hKW hsep σ hσ
  have hU : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    isOpen_Ioo.prod hW.isOpen_image
  have hphase : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => normalPhase p W z.2)
      (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    (contMDiffOn_normalPhase hW).comp contMDiffOn_snd (fun _ hz => hz.2)
  have htime : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => z.1) (Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W)) :=
    contMDiffOn_fst
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ Ioo (-1 : ℝ) 2 ×ˢ (riemannianExp I M p '' W) := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hKW hz.2⟩
  have hpos : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ K, 0 < normalPhase p W z.2 :=
    fun z hz => (normalPhase_pos_iff hW (hKW hz.2)).mpr (hsep z.2 hz.2)
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_twoFormHeatOperator_residual_offDiagonal
      g hU (e := fun _ => normalPhase p W) (τ := id) hphase htime
      (a := fun _ => σ) 0 (fun _ _ => hσ) (isCompact_Icc.prod hK) hsub hpos 2 b 1
      (fun z hz => phase_inner g p W hW z.2 hz.2)
  refine ⟨A, hA, fun t ht q hq j hj => ?_⟩
  have h := hbound (t, q) ⟨⟨ht.1.le, ht.2⟩, hq⟩ ht j hj
  dsimp only [id_eq] at h ⊢
  rw [hdim] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h


-- The nonsingular residual coefficient vanishes exactly at time zero for every finite order.
example (g : SmoothRiemannianMetric I M) (d : ℝ) (φ : M → ℝ)
    (a : ℕ → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (q : M) :
    bundleGaussianResidualCoefficient g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) d φ a N 0 q = 0 := by
  simp [bundleGaussianResidualCoefficient, eikonalGaussianConnLap]

end IndexTheory
