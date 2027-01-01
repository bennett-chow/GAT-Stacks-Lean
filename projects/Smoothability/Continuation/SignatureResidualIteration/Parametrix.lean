import Continuation.SignatureResidualIteration.TimeBound
import Continuation.DiracNormalPhase.Gradient
import Continuation.SignatureJointResidual.Parametrix

/-! Uniform compact-family residual bounds for the actual common-chart signature parametrix. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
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

omit [T2Space M] [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem drop_middle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContMDiff ((I.prod 𝓘(ℝ, F)).prod I) (I.prod I) ∞
      (fun z : (M × F) × M => (z.1.1, z.2)) :=
  contMDiff_fst.fst.prodMk contMDiff_snd

/-- The actual joint signature parametrix has uniform bounds on every finite residual power
on each compact
subset of its common chart and each bounded set of initial model forms. The bound retains
its exact dimensional time exponent and exponential phase, uniformly as positive time
tends to zero on each bounded time interval. All original geometric data are retained. -/
theorem exists_joint_radial_twoForm_heat_parametrix_iterate_bound (g : SmoothRiemannianMetric I M)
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
          (∀ K : Set (M × M), IsCompact K → K ⊆ χ.target → ∀ R T₀ : ℝ, ∀ N m : ℕ,
            ∃ A ≥ 0, ∀ z ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ R →
            ∀ t ∈ Ioc 0 T₀, ∀ j ≤ m,
              let φ := normalPhase z.1 ((e.symmL ℝ z.1) '' Metric.ball 0 (2 * r))
              let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
                (metricTwoFormCurvaturePotential g) (Φ z.1) (fun y => (χ.symm (z.1, y)).2)
                (normalizedParamDensity g (Φ z.1)) (T z.1) a
              let P := bundleGaussianPolynomial (Module.finrank ℝ E) φ C N
              let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
                metricTwoFormCurvaturePotential g x (ψ x)
              let v := ((L^[j]) (fun x => deriv (fun s => P s x) t - L (P t) x)) z.2
              (twoFormMetricData g z.2).inner v v ≤
                A * t ^ (2 * N - (Module.finrank ℝ E : ℝ) - 4 * j) * Real.exp (-φ z.2 / t)) ∧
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
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, hformula⟩ :=
    exists_joint_radial_twoForm_heat_parametrix g e f hc hcf
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, hout, hz,
    hpos, hJ, hJzero, T, hT, hgerm, hC, hagree, hnorm, hphase, ?_, hformula⟩
  intro K hK hKD R T₀ N m
  let D : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M) := {z | (z.1.1, z.2) ∈ χ.target}
  let F : ((M × M) × (E [⋀^Fin 2]→L[ℝ] ℝ)) → (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M :=
    fun z => ((z.1.1, z.2), z.1.2)
  let K' := F '' (K ×ˢ Metric.closedBall 0 R)
  have hD : IsOpen D := χ.open_target.preimage (continuous_fst.fst.prodMk continuous_snd)
  have hK' : IsCompact K' := (hK.prod (isCompact_closedBall 0 R)).image
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have hsub : K' ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKD hz.1
  let C := fun (k : ℕ) (p : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) =>
    bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) (Φ p.1) (fun y => (χ.symm (p.1, y)).2)
      (normalizedParamDensity g (Φ p.1)) (T p.1) p.2 k
  let φ := fun (p : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) =>
    normalPhase p.1 ((e.symmL ℝ p.1) '' Metric.ball 0 (2 * r))
  have hdrop : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    drop_middle
  have hφ : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry φ) D :=
    hphase.comp (f := fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2))
      hdrop.contMDiffOn (fun _ hz => hz)
  have hpoint : ∀ q ∈ χ.target, ∃ v ∈ Metric.ball (0 : E) (2 * r),
      q.1 ∈ S ∧ Φ q.1 v = q.2 := by
    intro q hq
    have hinv := χ.map_target hq
    have hbase := hb q hq
    have he : χ.symm q = (q.1, (χ.symm q).2) := Prod.ext hbase rfl
    have hsrc : (q.1, (χ.symm q).2) ∈ χ.source := by rw [← he]; exact hinv
    have hpair := hs ▸ hsrc
    refine ⟨(χ.symm q).2, hpair.2, hpair.1, ?_⟩
    have h := χ.right_inv hq
    rw [he, hf _ hsrc] at h
    exact congrArg Prod.snd h
  have heik : ∀ z ∈ D, g.inner z.2 (mgradient I (φ z.1) z.2)
      (mgradient I (φ z.1) z.2) = 2 * φ z.1 z.2 := by
    intro z hz
    obtain ⟨v, hv, hx, hforward⟩ := hpoint (z.1.1, z.2) hz
    apply phase_inner g z.1.1 _ (hnorm z.1.1 hx) z.2
    refine ⟨e.symmL ℝ z.1.1 v, ⟨v, hv, rfl⟩, ?_⟩
    exact (congrFun (expMap_eq_riemannianExp g z.1.1) _).symm.trans hforward
  have htr : ∀ z ∈ D, ∀ k ≤ N,
      ((LeviCivita g).alternating 2) (C k z.1) z.2 (mgradient I (φ z.1) z.2) +
        ((k : ℝ) + (laplaceBeltrami I (φ z.1) z.2 - Module.finrank ℝ E) / 2) •
          C k z.1 z.2 =
        match k with
        | 0 => 0
        | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (C j z.1) z.2 -
          metricTwoFormCurvaturePotential g z.2 (C j z.1 z.2) := by
    intro z hz k _
    obtain ⟨v, hv, hx, hforward⟩ := hpoint (z.1.1, z.2) hz
    let B : M → Prop := fun y =>
      ((LeviCivita g).alternating 2) (C k z.1) y (mgradient I (φ z.1) y) +
        ((k : ℝ) + (laplaceBeltrami I (φ z.1) y - Module.finrank ℝ E) / 2) • C k z.1 y =
        match k with
        | 0 => 0
        | j + 1 => rawBundleConnLap g ((LeviCivita g).alternating 2) (C j z.1) y -
          metricTwoFormCurvaturePotential g y (C j z.1 y)
    have h : B (Φ z.1.1 v) := by
      cases k <;> exact (hformula z.1.1 hx v hv z.1.2).1 _
    have hh : B z.2 := Eq.mp (congrArg B hforward) h
    cases k <;> exact hh
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_time_bound_iterate_twoFormHeatOperator_residual_of_transport g hD
      (e := φ) hφ (a := C) N (fun k _ => hC k) hK' hsub m T₀ heik htr
  refine ⟨A, hA, ?_⟩
  rintro ⟨x, q⟩ hxq a ha t ht j hj
  exact hbound ((x, a), q)
    ⟨((x, q), a), ⟨hxq, mem_closedBall_zero_iff.mpr ha⟩, rfl⟩ t ht j hj

end IndexTheory
