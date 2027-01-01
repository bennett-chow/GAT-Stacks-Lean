import IndexTheory.EllReg.TwoFormColumn
import IndexTheory.Analysis.ZeroFormJointHeatCoefficients
import IndexTheory.Analysis.OneFormJointHeatCoefficients

/-!
# The Gaussian column in degrees zero, one and two

`ColumnData g K c₀ Ω` is the output of the Gaussian-column construction for `L = Δ_raw − K` on
`m`-forms (the conclusion of `exists_twoForm_column`). It holds for zero-forms (`K = 0`),
one-forms (`K = Ric`, `exists_oneForm_column`) and two-forms (`K` the Weitzenböck curvature
potential).
-/

noncomputable section

open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

namespace EllReg

section FormColumn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

private local instance fcMeas : MeasurableSpace M := borel M
private local instance fcBorel : BorelSpace M := ⟨rfl⟩

variable {m : ℕ} in
/-- The output of the Gaussian-column construction for `L = Δ_raw − K` on `m`-forms near `c₀`,
inside `Ω` (the conclusion of `exists_twoForm_column`, in every degree). -/
def ColumnData (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : ContMDiffSection 𝓘(ℝ, E) ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ))
    (c₀ : M) (Ω : Set M) : Prop :=
    ∃ (U V : Set M) (χ : M → ℝ) (e : M → M → ℝ)
      (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace 𝓘(ℝ, E) q [⋀^Fin m]→L[ℝ] ℝ),
      IsOpen U ∧ c₀ ∈ U ∧ IsCompact (closure U) ∧ IsOpen V ∧ closure U ⊆ V ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ closure U ⊆ tsupport χ ∧
      tsupport χ ⊆ Ω ∧ tsupport χ ⊆ (chartAt E c₀).source ∧
      tsupport χ ⊆ (formTriv (m := m) (E := E) c₀).baseSet ∧
      ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
      (∀ p ∈ V, ∀ q, 0 ≤ e p q) ∧
      (∀ j : ℕ, ContMDiffOn ((𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod 𝓘(ℝ, E))
        (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x [⋀^Fin m]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
      (∃ (W : Set (M × M)) (c₁ : ℝ), IsOpen W ∧ 0 < c₁ ∧
        (∀ p ∈ closure U, ∀ q, (p, q) ∉ W → c₁ ≤ e p q) ∧
        ∀ N : ℕ, ∀ z ∈ W, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
          ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e z.1 z.2 / (2 * s))) •
            ((e z.1 z.2 / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
              ∑ k ∈ Finset.range (N + 1),
                ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
          (rawBundleConnLap g ((LeviCivita g).alternating m)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
                (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
            K z.2 (bundleGaussianPolynomial
              (Module.finrank ℝ E : ℝ) (e z.1) (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
            (rawBundleConnLap g ((LeviCivita g).alternating m)
                (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
              K z.2 (χ z.2 ^ 2 • C z.1 a N z.2))) ∧
      (∀ N : ℕ, 6 ≤ N → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ∃ A : ℝ, ∀ p ∈ closure U,
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        metricExteriorInnerAt g x (resExt g (K) χ e C N s p a x)
          (resExt g (K) χ e C N s p a x) ≤ A) ∧
      (∀ (N : ℕ) (a : E [⋀^Fin m]→L[ℝ] ℝ), ∃ A : ℝ, ∀ ψ : M → ℝ, Continuous ψ →
        (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) → tsupport ψ ⊆ closure U → ∀ x : M, ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
          (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (N : ℕ) (a : E [⋀^Fin m]→L[ℝ] ℝ), ∃ A : ℝ, ∀ p ∈ closure U, ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ x, Real.sqrt (metricExteriorInnerAt g x (colExt χ e C N s p a x)
          (colExt χ e C N s p a x)) ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g ≤ A) ∧
      (∀ (N : ℕ), ∀ p ∈ closure U, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ)
        (h : DifferentialForm 𝓘(ℝ, E) M m),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (colExt χ e C N s p a x)
            ∂riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p)
            ((formTriv (m := m) (E := E) c₀).symmL ℝ p a))))

/-- **The zero-form Gaussian column** (`K = 0`). -/
theorem exists_zeroForm_column (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c₀ : M) {Ω : Set M} (hΩ : IsOpen Ω) (hc₀ : c₀ ∈ Ω) :
    ColumnData (m := 0) g 0 c₀ Ω := by
  unfold ColumnData
  have : NeZero (Module.finrank ℝ E) := ⟨by
    intro h; rw [h] at hn; norm_num at hn⟩
  refine of_riemannianBundle_instances_ellreg g (fun hEnorm => ?_)
  obtain ⟨D, hD, hcD, hDB, C, hC, hcent, hR⟩ := exists_zeroForm_joint_heat_coefficients g hEnorm c₀
  let B0 : Set M := (formTriv (m := 0) (E := E) c₀).baseSet
  let D' : Set (M × M) := D ∩ {z | z.2 ∈ Ω ∩ (chartAt E c₀).source ∩ B0}
  have hD' : IsOpen D' := hD.inter (((hΩ.inter (chartAt E c₀).open_source).inter
    (formTriv (m := 0) (E := E) c₀).open_baseSet).preimage continuous_snd)
  have hcD' : (c₀, c₀) ∈ D' := ⟨hcD, ⟨hc₀, mem_chart_source E c₀⟩,
    mem_baseSet_trivializationAt (E [⋀^Fin 0]→L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] ℝ) c₀⟩
  have hD'D : D' ⊆ D := fun z hz => hz.1
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := hn.le
  obtain ⟨U, hU, hcU, hUc, hdiagD, χ, hχ, hχc, hχ1, hχD, hrχ, V, e, hV, hUV, hUch, he, he0, hediag,
    hβ, ⟨W, c₁, hW, hc₁, hgap, hnear⟩, hres3, hmain⟩ :=
    exists_local_gaussianColumn_allN g hEnorm (standardDiagonalInverseBranch g hEnorm c₀) hD' hcD'
      (hD'D.trans hDB) (0) C
      (fun j => (hC j).mono (fun z hz => hD'D hz))
      (fun N z hz a s hs => by
        simp only [ContMDiffSection.coe_zero, Pi.zero_apply, _root_.zero_apply,
          sub_zero]
        exact hR z (hD'D hz) a N s hs) hd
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

/-- **The one-form Gaussian column** (`K = Ric`). -/
theorem exists_oneForm_column (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c₀ : M) {Ω : Set M} (hΩ : IsOpen Ω) (hc₀ : c₀ ∈ Ω) :
    ColumnData (m := 1) g (oneFormRicciPotential g) c₀ Ω := by
  unfold ColumnData
  have : NeZero (Module.finrank ℝ E) := ⟨by
    intro h; rw [h] at hn; norm_num at hn⟩
  refine of_riemannianBundle_instances_ellreg g (fun hEnorm => ?_)
  obtain ⟨D, hD, hcD, hDB, C, hC, hcent, hR⟩ := exists_oneForm_joint_heat_coefficients g hEnorm c₀
  let B0 : Set M := (formTriv (m := 1) (E := E) c₀).baseSet
  let D' : Set (M × M) := D ∩ {z | z.2 ∈ Ω ∩ (chartAt E c₀).source ∩ B0}
  have hD' : IsOpen D' := hD.inter (((hΩ.inter (chartAt E c₀).open_source).inter
    (formTriv (m := 1) (E := E) c₀).open_baseSet).preimage continuous_snd)
  have hcD' : (c₀, c₀) ∈ D' := ⟨hcD, ⟨hc₀, mem_chart_source E c₀⟩,
    mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x : M => TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) c₀⟩
  have hD'D : D' ⊆ D := fun z hz => hz.1
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := hn.le
  obtain ⟨U, hU, hcU, hUc, hdiagD, χ, hχ, hχc, hχ1, hχD, hrχ, V, e, hV, hUV, hUch, he, he0, hediag,
    hβ, ⟨W, c₁, hW, hc₁, hgap, hnear⟩, hres3, hmain⟩ :=
    exists_local_gaussianColumn_allN g hEnorm (standardDiagonalInverseBranch g hEnorm c₀) hD' hcD'
      (hD'D.trans hDB) ((oneFormRicciPotential g)) C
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

/-- The two-form column as `ColumnData`. -/
theorem twoForm_columnData (hn : (Module.finrank ℝ E : ℝ) = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c₀ : M) {Ω : Set M} (hΩ : IsOpen Ω) (hc₀ : c₀ ∈ Ω) :
    ColumnData g (metricTwoFormCurvaturePotential g) c₀ Ω :=
  exists_twoForm_column hn g c₀ hΩ hc₀

end FormColumn

end EllReg

end IndexTheory
