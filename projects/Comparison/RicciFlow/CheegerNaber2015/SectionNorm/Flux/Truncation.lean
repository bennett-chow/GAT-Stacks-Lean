import RicciFlow.CheegerNaber2015.SectionNorm.Flux.Green
import RicciFlow.CheegerNaber2015.SectionNorm.Flux.Normal
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Manifold.SmoothLocalExtension
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! The geometric boundary term for a positive truncation of a bundle norm. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem contMDiffAt_of_nonneg_sq {q : M → ℝ} (hq0 : ∀ x, 0 ≤ q x)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2)) {x : M} (hx : 0 < q x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q x := by
  have h := (Real.contDiffAt_sqrt (pow_ne_zero 2 hx.ne')).contMDiffAt.comp x he.contMDiffAt
  change ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (q y ^ 2)) x at h
  simpa only [Real.sqrt_sq (hq0 _)] using h

/-- Green's identity for the positive truncation (q−r)₊. Its boundary integral
is the induced hypersurface integral of the true gradient length, including
for q = |W| with a zero set and a section defined only on the open base. -/
theorem positive_truncation_regularLevel_flux (g : SmoothRiemannianMetric I M)
    {q : M → ℝ} (hq0 : ∀ x, 0 ≤ q x) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2))
    {r : ℝ} (hr : 0 < r) (hreg : ∀ x, -(q x ^ 2) = -(r ^ 2) →
      ¬ IsCriticalPointAt I (fun y => -(q y ^ 2)) x)
    (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
    regularLevelIntegral I g (fun y => -(q y ^ 2)) (-(r ^ 2)) he.neg hreg
      (fun x => φ x * Real.sqrt (normGradSqFun g q x)) =
    (∫ x in {x | r ≤ q x}, (q x - r) * ΔG g φ x ∂riemannianVolumeMeasure I M g) -
      ∫ x in {x | r ≤ q x}, φ x * laplacian (LeviCivita g) g q x
        ∂riemannianVolumeMeasure I M g := by
  let f := fun y => -(q y ^ 2)
  let a := -(r ^ 2)
  let S := {x | r ≤ q x}
  let U := {x | 0 < q x}
  have hqc : Continuous q := by
    simpa only [Real.sqrt_sq (hq0 _)] using he.continuous.sqrt
  have hS : IsClosed S := isClosed_le continuous_const hqc
  have hU : IsOpen U := isOpen_lt continuous_const hqc
  have hSU : S ⊆ U := fun _ hx => lt_of_lt_of_le hr hx
  have hqx {x : M} (hx : x ∈ U) := contMDiffAt_of_nonneg_sq hq0 he hx
  obtain ⟨F, hF, hFq⟩ := exists_contMDiff_eq_near_closed_of_contMDiffOn
    hS hU hSU (fun x hx => (hqx (x := x) hx).contMDiffWithinAt)
  let K := tsupport (φ : M → ℝ) ∪ tsupport (ΔG g φ)
  have hK : IsCompact K := hφ.union (hasCompactSupport_divergence_g g
    (hasCompactSupport_grad_g g φ hφ))
  obtain ⟨χ, hχ, hcχ, hχ1, _, _⟩ := Analysis.exists_mfd_bump
    (I := I) hK isOpen_univ (subset_univ _)
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun x => χ x * (F x - r), hχ.mul (hF.sub contMDiff_const)⟩
  have hch : HasCompactSupport (h : M → ℝ) := hcχ.mul_right
  have hh {x : M} (hx : x ∈ S) (hxK : x ∈ K) :
      (h : M → ℝ) =ᶠ[𝓝 x] fun y => q y - r := by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hxK), hFq x hx] with y hy hy'
    change χ y * (F y - r) = q y - r
    rw [show χ y = 1 from hy, hy', one_mul]
  have hlevel {x : M} (hx : f x = a) : q x = r := by
    change -(q x ^ 2) = -(r ^ 2) at hx
    nlinarith only [hx, hq0 x, hr]
  have hz (x : M) (hx : f x = a) : h x = 0 := by
    have hy := hlevel hx
    have hy' : x ∈ S := le_of_eq hy.symm
    change χ x * (F x - r) = 0
    rw [(hFq x hy').eq_of_nhds, hy, sub_self, mul_zero]
  have hdom : {x | f x ≤ a} = S := by
    ext x
    change -(q x ^ 2) ≤ -(r ^ 2) ↔ r ≤ q x
    constructor <;> intro hx <;> nlinarith only [hx, hq0 x, hr]
  have hgreen := sublevel_green_of_vanishing_on_level I g f a he.neg hreg φ h hφ hch hz
  rw [hdom] at hgreen
  have hleft := setIntegral_congr_fun (μ := riemannianVolumeMeasure I M g) hS.measurableSet
    (f := fun x => h x * ΔG g φ x) (g := fun x => (q x - r) * ΔG g φ x) (by
      intro x hx
      dsimp only
      by_cases hxK : x ∈ K
      · rw [(hh hx hxK).eq_of_nhds]
      · rw [show ΔG g φ x = 0 from image_eq_zero_of_notMem_tsupport (fun hy => hxK (Or.inr hy))]
        simp)
  have hright := setIntegral_congr_fun (μ := riemannianVolumeMeasure I M g) hS.measurableSet
    (f := fun x => φ x * ΔG g h x) (g := fun x => φ x * laplacian (LeviCivita g) g q x) (by
      intro x hx
      dsimp only
      by_cases hxK : x ∈ K
      · congr 1
        have hq := hqx (hSU hx)
        change ΔG g ⟨_, h.contMDiff⟩ x = _
        rw [← laplacian_levi_eq g h.contMDiff,
          laplacian_congr_of_eventuallyEq (LeviCivita g) g h.contMDiff.contMDiffAt
            (hq.sub contMDiffAt_const) (hh hx hxK),
          laplacian_sub_at_of_contMDiffAt (LeviCivita g) g hq contMDiffAt_const,
          laplacian_const, sub_zero]
      · rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport (fun hy => hxK (Or.inl hy))]
        simp)
  rw [hleft, hright] at hgreen
  rw [hgreen, ← regularLevelIntegral_neg]
  apply regularLevelIntegral_congr
  intro x hx
  by_cases hxK : x ∈ K
  · have hxS : x ∈ S := (hlevel hx).symm.le
    have hq := (hqx (hSU hxS)).mdifferentiableAt (by simp)
    have hgrad : gradG g h x = gradientFun g q x := by
      change gradFun g h x = gradFun g q x
      have heq := (hh hxS hxK).mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
      calc
        gradFun g h x = gradFun g (fun y => q y - r) x := by
          simp only [gradFun_def, heq]
          rfl
        _ = _ := by
          change gradientFun g (fun y => q y - r) x = gradientFun g q x
          rw [gradientFun_sub g hq (mdifferentiableAt_const (c := r)), gradientFun_const, sub_zero]
    have hn := normalDerivative_neg_sq g hq (hSU hxS)
    change φ x * Real.sqrt (normGradSqFun g q x) = -(φ x *
      (Real.sqrt (normGradSqFun g f x))⁻¹ * mvfderiv I f x (gradG g h x))
    rw [hgrad, mul_assoc, hn]
    ring
  · have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hxK (Or.inl hy))
    simp [hzero]

end DifferentialGeometry
