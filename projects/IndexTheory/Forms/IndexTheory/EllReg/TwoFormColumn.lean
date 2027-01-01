import IndexTheory.EllReg.LocalColumn
import IndexTheory.EllReg.ColumnCalculus
import IndexTheory.Analysis.TwoFormJointHeatCoefficients

/-!
# The two-form Gaussian column on a closed four-manifold

`exists_twoForm_column` packages, for the Hodge Laplacian on two-forms (`L = Δ_raw − K` with the
Weitzenböck potential `K`), the local Gaussian column of `exists_local_gaussianColumn_allN` built
from the actual heat coefficients `exists_twoForm_joint_heat_coefficients`, read through the
extended column `colExt` and residual `resExt`. All Riemannian instances are set up inside the
proof, so the statement lives in the plain manifold context.
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section Adapter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Instance adapter**: a statement about a smooth metric on a compact manifold may be proved
with the Riemannian bundle structure, the Riemannian distance and its completeness available as
instances. -/
theorem of_riemannianBundle_instances_ellreg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {motive : Prop}
    (h : ∀ [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)] [PseudoEMetricSpace M]
      [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)],
      IsMetricNorm g → motive) : motive := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  exact h hEnorm

end Adapter

section TwoFormColumn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance tfcMeas : MeasurableSpace M := borel M
private local instance tfcBorel : BorelSpace M := ⟨rfl⟩

/-- **The two-form Gaussian column near a point of a closed four-manifold.** -/
theorem exists_twoForm_column (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c₀ : M) {Ω : Set M} (hΩ : IsOpen Ω) (hc₀ : c₀ ∈ Ω) :
    ∃ (U V : Set M) (χ : M → ℝ) (e : M → M → ℝ)
      (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin 2]→L[ℝ] ℝ),
      IsOpen U ∧ c₀ ∈ U ∧ IsCompact (closure U) ∧ IsOpen V ∧ closure U ⊆ V ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ closure U ⊆ tsupport χ ∧
      tsupport χ ⊆ Ω ∧ tsupport χ ⊆ (chartAt E c₀).source ∧
      tsupport χ ⊆ (formTriv (m := 2) (E := E) c₀).baseSet ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
      (∀ p ∈ V, ∀ q, 0 ≤ e p q) ∧
      (∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
        (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
      (∃ (W : Set (M × M)) (c₁ : ℝ), IsOpen W ∧ 0 < c₁ ∧
        (∀ p ∈ closure U, ∀ q, (p, q) ∉ W → c₁ ≤ e p q) ∧
        ∀ N : ℕ, ∀ z ∈ W, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ), 0 < s →
          ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e z.1 z.2 / (2 * s))) •
            ((e z.1 z.2 / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
              ∑ k ∈ Finset.range (N + 1),
                ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
                (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
            metricTwoFormCurvaturePotential g z.2 (bundleGaussianPolynomial
              (Module.finrank ℝ E : ℝ) (e z.1) (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
              metricTwoFormCurvaturePotential g z.2 (χ z.2 ^ 2 • C z.1 a N z.2))) ∧
      (∀ N : ℕ, 6 ≤ N → ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ∃ A : ℝ, ∀ p ∈ closure U,
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        metricExteriorInnerAt g x (resExt g (metricTwoFormCurvaturePotential g) χ e C N s p a x)
          (resExt g (metricTwoFormCurvaturePotential g) χ e C N s p a x) ≤ A) ∧
      (∀ (N : ℕ) (a : E [⋀^Fin 2]→L[ℝ] ℝ), ∃ A : ℝ, ∀ ψ : M → ℝ, Continuous ψ →
        (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) → tsupport ψ ⊆ closure U → ∀ x : M, ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
          (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (N : ℕ) (a : E [⋀^Fin 2]→L[ℝ] ℝ), ∃ A : ℝ, ∀ p ∈ closure U, ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ x, Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
          (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (N : ℕ), ∀ p ∈ closure U, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ)
        (h : DifferentialForm 𝓘(ℝ, E) M 2),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (colExt χ e C N s p a x)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p)
            ((formTriv (m := 2) (E := E) c₀).symmL ℝ p a)))) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by
    intro h; rw [h] at hn; norm_num at hn⟩
  refine of_riemannianBundle_instances_ellreg g (fun hEnorm => ?_)
  obtain ⟨D, hD, hcD, hDB, C, hC, hcent, hR⟩ := exists_twoForm_joint_heat_coefficients g hEnorm c₀
  let B0 : Set M := (formTriv (m := 2) (E := E) c₀).baseSet
  let D' : Set (M × M) := D ∩ {z | z.2 ∈ Ω ∩ (chartAt E c₀).source ∩ B0}
  have hD' : IsOpen D' := hD.inter (((hΩ.inter (chartAt E c₀).open_source).inter
    (formTriv (m := 2) (E := E) c₀).open_baseSet).preimage continuous_snd)
  have hcD' : (c₀, c₀) ∈ D' := ⟨hcD, ⟨hc₀, mem_chart_source E c₀⟩,
    mem_baseSet_trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) c₀⟩
  have hD'D : D' ⊆ D := fun z hz => hz.1
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := hn.le
  obtain ⟨U, hU, hcU, hUc, hdiagD, χ, hχ, hχc, hχ1, hχD, hrχ, V, e, hV, hUV, hUch, he, he0, hediag,
    hβ, ⟨W, c₁, hW, hc₁, hgap, hnear⟩, hres3, hmain⟩ :=
    exists_local_gaussianColumn_allN g hEnorm (standardDiagonalInverseBranch g hEnorm c₀) hD' hcD'
      (hD'D.trans hDB) (metricTwoFormCurvaturePotential g) C
      (fun j => (hC j).mono (fun z hz => hD'D hz))
      (fun N z hz a s hs => hR z (hD'D hz) a N s hs) hd
  have hcUc : c₀ ∈ closure U := subset_closure hcU
  have hχsub : ∀ q ∈ tsupport χ, q ∈ Ω ∩ (chartAt E c₀).source ∩ B0 := fun q hq =>
    (hχD c₀ hcUc q hq).2
  refine ⟨U, V, χ, e, C, hU, hcU, hUc, hV, hUV, hχ, hχc, ?_, fun q hq => (hχsub q hq).1.1,
    fun q hq => (hχsub q hq).1.2, fun q hq => (hχsub q hq).2, he, he0, hβ,
    ⟨W, c₁, hW, hc₁, hgap, hnear⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine subset_tsupport χ ?_
    rw [Function.mem_support, (hχ1 p hp).self_of_nhds]
    exact one_ne_zero
  · intro N hN a
    obtain ⟨A, hA0, hA⟩ := hres3 N hN ‖a‖
    refine ⟨A, fun p hp s hs x => ?_⟩
    rw [resExt_of_pos hn hs.1]
    have h1 := hA p hp a le_rfl s hs x
    have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
    exact h1.trans (mul_le_of_le_one_right hA0 hs4)
  · intro N a
    obtain ⟨h2c, -, -⟩ := hmain N
    obtain ⟨A, -, hA⟩ := h2c ‖a‖
    refine ⟨A, fun ψ hψc hψ hψU x s hs => ?_⟩
    have h1 := hA ψ hψc hψ hψU a le_rfl x s hs
    have heq : ∀ p, colExt χ e C N s p a = bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
        (fun j y => χ y ^ 2 • C p a j y) N s := fun p => colExt_of_pos χ e C N hn hs.1 p a
    simp only [heq]
    exact h1
  · intro N a
    obtain ⟨-, h2x, -⟩ := hmain N
    obtain ⟨A, -, hA⟩ := h2x ‖a‖
    refine ⟨A, fun p hp s hs => ?_⟩
    have h1 := hA p hp a le_rfl s hs
    rw [colExt_of_pos χ e C N hn hs.1 p a]
    exact h1
  · intro N p hp a h
    obtain ⟨-, -, h4⟩ := hmain N
    have h1 := h4 p hp a h
    rw [hcent p (hD'D (hdiagD p hp)) a] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [colExt_of_pos χ e C N hn hs p a]

end TwoFormColumn

end EllReg

end IndexTheory
