import Continuation.SignatureJointRescaling.Chart
import Continuation.SignatureJointCoefficients.ActionRegularity
import Continuation.SignatureJointCoefficients.InverseGerm
import Continuation.SignatureCoordinateNaturality.FramedAgreement

/-! Joint coefficients of the actual alternating connection and two-form curvature potential. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory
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

/-- The actual two-form coefficient recursion is jointly smooth in center, initial form
and endpoint, for every finite order on one original exponential chart. Its normalized density
and radial frame are produced from the original geometry, and each center germ recovers the
unchanged original radial coefficient. The same frame is parallel along all radial
segments of the common product source, including their centers and endpoints. -/
theorem exists_joint_radial_twoForm_heat_coefficients_parallel (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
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
          ∀ x ∈ S, ∀ v ∈ Metric.ball (0 : E) (2 * r), ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
            MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
              (fun t : ℝ => (⟨Φ x (t • v), T x (Φ x (t • v)) a⟩ :
                TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
                  (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) (Icc 0 1) ∧
            ∀ t ∈ Icc (0 : ℝ) 1,
              ((LeviCivita g).alternating 2).derivAlongWithin
                (fun s : ℝ => Φ x (s • v)) (fun s => T x (Φ x (s • v)) a)
                (Icc 0 1) t = 0 := by
  dsimp only
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, htarget, hz,
    hJpos, hJ, hJzero, T, hT, hgerm, hpar⟩ := exists_joint_radial_alternating_parallel_frame_chart
      g e 2 f hc hcf
  let Ψ : M → M → E := fun x q => (χ.symm (x, q)).2
  have hbase : ∀ z ∈ χ.source, (χ z).1 = z.1 :=
    fun z hz => congrArg Prod.fst (hf z hz)
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) χ.source :=
    (contMDiff_snd.comp_contMDiffOn hχ).congr
      (fun z hz => (congrArg Prod.snd (hf z hz)).symm)
  have hΨ : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) χ.target :=
    contMDiff_snd.comp_contMDiffOn hi
  have hΦD : MapsTo (fun z : M × E => (z.1, Φ z.1 z.2)) χ.source χ.target := by
    intro z hz
    have h := χ.map_source hz
    rw [hf z hz] at h
    exact h
  have hΨU : MapsTo (fun z : M × M => (z.1, Ψ z.1 z.2)) χ.target χ.source := by
    intro z hz
    have h := χ.map_target hz
    have heq : χ.symm z = (z.1, Ψ z.1 z.2) := Prod.ext (hb z hz) rfl
    rwa [heq] at h
  refine ⟨S, hS, hcS, hSef, r, hr, χ, hs, hf, hχ, hi, hm, hd, hb, htarget, hz,
    hJpos, hJ, hJzero, T, hT, hgerm, ?_, ?_, hpar⟩
  · intro n
    have hTa (v : E [⋀^Fin 2]→L[ℝ] ℝ) :
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : M × M => (⟨z.2, T z.1 z.2 v⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) χ.target :=
      hT.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        (fun z hz => ⟨hz, mem_univ v⟩)
    exact contMDiffOn_bundleHeatCoefficientInCoordinates_joint_of_apply
      (P := M) (IP := I) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
      g ((LeviCivita g).alternating 2) inferInstance
      (metricTwoFormCurvaturePotential g).contMDiff
      (Φ := Φ) (Ψ := Ψ) (J := fun x => normalizedParamDensity g (Φ x)) (T := T)
      (S := S) (U := Metric.ball 0 (2 * r)) (D := χ.target)
      hS Metric.isOpen_ball ((convex_ball (0 : E) (2 * r)).starConvex
        (Metric.mem_ball_self (mul_pos (by norm_num) hr))) χ.open_target
      (hs ▸ hΦ) hΨ (hs ▸ hJ) (fun z hz => hJpos z (hs.symm ▸ hz))
      (fun z hz => hΦD (hs.symm ▸ hz)) (fun z hz => hs ▸ hΨU hz) hTa n
  · intro x hx a n
    let L : E ≃L[ℝ] E := (e.continuousLinearEquivAt ℝ x (hSef hx).1).symm
    let A : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
      (f.continuousLinearEquivAt ℝ x (hSef hx).2).symm
    have hL (v : E) : e.symmL ℝ x v = L v :=
      (congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) (hSef hx).1) v).symm
    have hA (v : E [⋀^Fin 2]→L[ℝ] ℝ) : f.symmL ℝ x v = A v :=
      (congrFun (f.symm_continuousLinearEquivAt_eq (R := ℝ) (hSef hx).2) v).symm
    have hΦeq : Φ x = expMap g x ∘ L := funext fun v => congrArg (expMap g x) (hL v)
    let ψ := χ.slice hbase x
    have h₀ : (0 : E) ∈ ψ.source := by
      change (x, (0 : E)) ∈ χ.source
      rw [hs]
      exact ⟨hx, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩
    have hψ : (ψ : E → M) =ᶠ[𝓝 (0 : E)] expMap g x ∘ L := by
      filter_upwards [ψ.open_source.mem_nhds h₀] with v hv
      change (χ (x, v)).2 = expMap g x (L v)
      rw [hf (x, v) hv]
      exact congrArg (expMap g x) (hL v)
    have hΨg := normalChartAt_eventuallyEq_linear_inverse g x L ψ h₀ hψ
    have hTg : ∀ᶠ q in 𝓝 x, ∀ v, T x q v = radialTransportAlternatingSection g x (A v) q := by
      filter_upwards [hgerm x hx] with q hq
      intro v
      rw [← hA v]
      exact hq v
    have h := bundleHeatCoefficientInCoordinates_framed_eventuallyEq_radialHeatCoefficient
      g x L A (T x) (Ψ x) hΨg hTg a n
    rw [← hΦeq, ← hA a] at h
    exact h

end IndexTheory
