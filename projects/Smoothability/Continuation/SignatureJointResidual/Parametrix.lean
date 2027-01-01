import Continuation.SignatureJointResidual.Composition
import Continuation.SignatureJointHeatTransport.Coefficients
import Continuation.SignatureJointPhase.Radial
import Continuation.DiracGaussianResidual.Residual

/-! The original joint two-form coefficients give an exact finite Gaussian parametrix. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private theorem phase_inner (g : SmoothRiemannianMetric I M) (p : M)
    (U : Set (TangentSpace I p)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    IsNormalDomain I M p U → ∀ q ∈ riemannianExp I M p '' U,
      inner ℝ (mgradient I (normalPhase p U) q) (mgradient I (normalPhase p U) q) =
        2 * normalPhase p U q := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hU q hq
  rw [real_inner_self_eq_norm_sq]
  exact norm_mgradient_normalPhase_sq hU hq

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem cancel_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (j l d : ℝ) (D A : W) (hj : j ≠ 0)
    (h : j • D + (((l - d) * j) / 2) • A = 0) :
    D + ((l - d) / 2) • A = 0 := by
  apply smul_right_injective W hj
  change j • (D + ((l - d) / 2) • A) = j • (0 : W)
  rw [smul_zero, ← h]
  module

private theorem cancel_succ {W : Type*} [AddCommGroup W] [Module ℝ W]
    (j l d k : ℝ) (D A S : W) (hj : j ≠ 0)
    (h : j • (D + k • A) + (((l - d) * j) / 2) • A = j • S) :
    D + (k + (l - d) / 2) • A = S := by
  apply smul_right_injective W hj
  change j • (D + (k + (l - d) / 2) • A) = j • S
  rw [← h]
  module

omit [I.Boundaryless] in
private theorem radial_covariant_endpoint
    (g : SmoothRiemannianMetric I M) (Φ : E → M) (φ : M → ℝ) (v : E)
    (σ : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ v)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun q => (⟨q, σ q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) (Φ v)) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    mgradient I φ (Φ v) = mfderiv 𝓘(ℝ, E) I Φ v v →
      ((LeviCivita g).alternating 2).derivAlongWithin
        (fun s => Φ (s • v)) (fun s => σ (Φ (s • v))) (Icc (0 : ℝ) 1) 1 =
      ((LeviCivita g).alternating 2) σ (Φ v) (mgradient I φ (Φ v)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro hgrad
  have hΦone : MDifferentiableAt 𝓘(ℝ, E) I Φ ((1 : ℝ) • v) := by
    rw [one_smul]
    exact hΦ
  have hσone : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun q => (⟨q, σ q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) (Φ ((1 : ℝ) • v)) := by
    rw [one_smul]
    exact hσ
  have hρ : HasDerivWithinAt (fun s : ℝ => s • v) v (Icc (0 : ℝ) 1) 1 := by
    have h := (hasDerivAt_id (1 : ℝ)).smul_const v
    rw [one_smul] at h
    exact h.hasDerivWithinAt
  have h := ((LeviCivita g).alternating 2).derivAlongWithin_comp_section hρ
    (uniqueDiffOn_Icc zero_lt_one (1 : ℝ) ⟨zero_le_one, le_rfl⟩) hΦone hσone
  have hvel : mfderiv 𝓘(ℝ, E) I Φ ((1 : ℝ) • v)
      ((NormedSpace.fromTangentSpace ((1 : ℝ) • v)).symm v) =
      mgradient I φ (Φ ((1 : ℝ) • v)) := by
    change (mfderiv 𝓘(ℝ, E) I Φ ((1 : ℝ) • v) v : E) = mgradient I φ (Φ ((1 : ℝ) • v))
    rw [one_smul]
    exact hgrad.symm
  rw [hvel] at h
  ext w
  have hh := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ => A w) h
  let B : M → ℝ := fun q => (((LeviCivita g).alternating 2) σ q (mgradient I φ q))
    (fun i => (show TangentSpace I q from w i))
  change _ = B (Φ ((1 : ℝ) • v)) at hh
  exact hh.trans (congrArg (fun u => B (Φ u)) (one_smul ℝ v))

/-- The actual jointly smooth two-form coefficients satisfy spatial gradient transport and
have exactly their last source as the residual of every finite Gaussian polynomial. The same
original exponential chart, positive density, phase and parallel frame serve all finite orders.
No transport, eikonal or analytic regularity premise is supplied by the caller. -/
theorem exists_joint_radial_twoForm_heat_parametrix (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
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
          ∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
            let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
            let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
              (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2)
              (normalizedParamDensity g (Φ x)) (T x) a
            (∀ k : ℕ,
              ((LeviCivita g).alternating 2) (C k) (Φ x v) (mgradient I φ (Φ x v)) +
                ((k : ℝ) + (laplaceBeltrami I φ (Φ x v) - Module.finrank ℝ E) / 2) •
                  C k (Φ x v) =
                match k with
                | 0 => 0
                | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (C j) (Φ x v) -
                  metricTwoFormCurvaturePotential g (Φ x v) (C j (Φ x v))) ∧
            ∀ N : ℕ, ∀ t > 0,
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C N
              deriv (fun s => P s (Φ x v)) t -
                  (rawBundleConnLap g ((LeviCivita g).alternating 2) (P t) (Φ x v) -
                    metricTwoFormCurvaturePotential g (Φ x v) (P t (Φ x v))) =
                (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                  Real.exp (-φ (Φ x v) / (2 * t))) * t ^ N) •
                  (rawBundleConnLap g ((LeviCivita g).alternating 2) (C N) (Φ x v) -
                    metricTwoFormCurvaturePotential g (Φ x v) (C N (Φ x v))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, -, htrans⟩ :=
    exists_joint_radial_twoForm_heat_coefficients_transport g e f hc hcf
  have h0 : (0 : E) ∈ Metric.ball 0 (2 * r) := Metric.mem_ball_self (mul_pos (by norm_num) hr)
  have hstar := (convex_ball (0 : E) (2 * r)).starConvex h0
  obtain ⟨hnorm, -, hphase⟩ := normalPhase_of_expMap_product_chart g e χ hs
    (fun x hx => (hSef hx).1) h0 hstar hf hχ hi hd
  have hrad := radial_normalPhase_of_expMap_product_chart g e χ hs
    (fun x hx => (hSef hx).1) h0 hstar hf hχ hi hd
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) χ.source :=
    (contMDiff_snd.comp_contMDiffOn hχ).congr
      (fun z hz => (congrArg Prod.snd (hf z hz)).symm)
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, ?_⟩
  intro x hx v hv a
  let φ := normalPhase x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r))
  let J := normalizedParamDensity g (Φ x)
  let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (Φ x) (fun y => (χ.symm (x, y)).2) J (T x) a
  let D : Set M := {q | (x, q) ∈ χ.target}
  have hD : IsOpen D := χ.open_target.preimage (continuous_const.prodMk continuous_id)
  have hmem (w : E) (hw : w ∈ Metric.ball 0 (2 * r)) : Φ x w ∈ D := by
    have h := χ.map_source (hs.symm ▸ (show (x, w) ∈ S ×ˢ Metric.ball 0 (2 * r) from ⟨hx, hw⟩))
    rw [hf _ (hs.symm ▸ ⟨hx, hw⟩)] at h
    exact h
  have hCs (k : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun q => (⟨q, C k q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) D :=
    (hC k).comp ((contMDiff_const (c := (x, a))).prodMk contMDiff_id).contMDiffOn
      (fun q hq => hq)
  have hφat : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ (Φ x v) := by
    have hvn : Φ x v ∈ riemannianExp I M x '' ((e.symmL ℝ x) '' Metric.ball 0 (2 * r)) :=
      ⟨e.symmL ℝ x v, ⟨v, hv, rfl⟩, (congrFun (expMap_eq_riemannianExp g x) _).symm⟩
    exact (contMDiffOn_normalPhase (hnorm x hx)).contMDiffAt
      ((hnorm x hx).isOpen_image.mem_nhds hvn)
  have hΦs : ContMDiffOn 𝓘(ℝ, E) I ∞ (Φ x) (Metric.ball 0 (2 * r)) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun w hw => hs.symm ▸ (show (x, w) ∈ S ×ˢ Metric.ball 0 (2 * r) from ⟨hx, hw⟩))
  have hcov (k : ℕ) : ((LeviCivita g).alternating 2).derivAlongWithin
      (fun s => Φ x (s • v)) (fun s => C k (Φ x (s • v))) (Icc (0 : ℝ) 1) 1 =
      ((LeviCivita g).alternating 2) (C k) (Φ x v) (mgradient I φ (Φ x v)) :=
    radial_covariant_endpoint g (Φ x) φ v (C k)
      ((hΦs.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
      (((hCs k).contMDiffAt (hD.mem_nhds (hmem v hv))).mdifferentiableAt (by simp))
      (hrad x hx v hv).2.2.1
  have hJd := (hrad x hx v hv).2.2.2.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one (1 : ℝ) ⟨zero_le_one, le_rfl⟩)
  have hj : J v ≠ 0 := (hpos (x, v) (hs.symm ▸ ⟨hx, hv⟩)).ne'
  have htransport (k : ℕ) :
      ((LeviCivita g).alternating 2) (C k) (Φ x v) (mgradient I φ (Φ x v)) +
        ((k : ℝ) + (laplaceBeltrami I φ (Φ x v) - Module.finrank ℝ E) / 2) • C k (Φ x v) =
      match k with
      | 0 => 0
      | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (C j) (Φ x v) -
        metricTwoFormCurvaturePotential g (Φ x v) (C j (Φ x v)) := by
    cases k with
    | zero =>
      have h := (htrans x hx v hv a).1 1 ⟨zero_le_one, le_rfl⟩
      change J ((1 : ℝ) • v) • ((LeviCivita g).alternating 2).derivAlongWithin
          (fun s => Φ x (s • v)) (fun s => C 0 (Φ x (s • v))) (Icc 0 1) 1 +
        (derivWithin (fun s : ℝ => J (s • v)) (Icc 0 1) 1 / 2) •
          C 0 (Φ x ((1 : ℝ) • v)) = 0 at h
      erw [one_smul] at h
      rw [hcov 0, hJd] at h
      simpa only [Nat.cast_zero, zero_add] using cancel_zero (J v)
        (laplaceBeltrami I φ (Φ x v)) (Module.finrank ℝ E) _ _ hj h
    | succ k =>
      have h := (htrans x hx v hv a).2 k 1 ⟨zero_le_one, le_rfl⟩
      change J ((1 : ℝ) • v) • ((1 : ℝ) •
          ((LeviCivita g).alternating 2).derivAlongWithin
            (fun s => Φ x (s • v)) (fun s => C (k + 1) (Φ x (s • v))) (Icc 0 1) 1 +
          ((k : ℝ) + 1) • C (k + 1) (Φ x ((1 : ℝ) • v))) +
        ((1 : ℝ) * derivWithin (fun s : ℝ => J (s • v)) (Icc 0 1) 1 / 2) •
          C (k + 1) (Φ x ((1 : ℝ) • v)) = J ((1 : ℝ) • v) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (C k) (Φ x ((1 : ℝ) • v)) -
              metricTwoFormCurvaturePotential g (Φ x ((1 : ℝ) • v))
                (C k (Φ x ((1 : ℝ) • v)))) at h
      erw [one_smul] at h
      simp only [one_mul] at h
      rw [hcov (k + 1), hJd] at h
      erw [one_smul] at h
      simpa only [Nat.cast_add, Nat.cast_one] using cancel_succ (J v)
        (laplaceBeltrami I φ (Φ x v)) (Module.finrank ℝ E) ((k : ℝ) + 1) _ _ _ hj h
  refine ⟨htransport, fun N t ht => ?_⟩
  have heik := phase_inner g x ((e.symmL ℝ x) '' Metric.ball 0 (2 * r)) (hnorm x hx)
    (Φ x v) ⟨e.symmL ℝ x v, ⟨v, hv, rfl⟩,
      (congrFun (expMap_eq_riemannianExp g x) _).symm⟩
  exact bundleGaussianPolynomial_residual_of_transport g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (Module.finrank ℝ E) φ C N
    (hφat.of_le (by simp))
    (fun k _ => ((hCs k).contMDiffAt (hD.mem_nhds (hmem v hv))).of_le (by simp))
    heik (fun k _ => htransport k) ht

end IndexTheory
