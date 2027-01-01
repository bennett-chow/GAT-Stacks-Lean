import IndexTheory.Analysis.LocalGaussianColumnP2P4Deg

/-!
# A local Gaussian column serving every order at once

`exists_local_gaussianColumn_allN` re-runs the construction of
`exists_local_gaussianColumn_parametrix_P2P4Deg` with the centres, cutoff and energy chosen before
the order `N`, so that one column datum carries (P2), (P4') and the residual bound for every `N`,
together with the exact near-diagonal residual formula and an energy gap off the near set.
-/

noncomputable section

namespace IndexTheory

namespace EllReg

section FibreNormHelpersLC
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem inner_smul_right_lc (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (α β : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (r • β) = r * metricExteriorInnerAt g x α β := by
  rw [metricExteriorInnerAt_symm, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm]

private theorem inner_sum_right_lc (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*}
    (s : Finset ι) (α : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (β : ι → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x α (∑ i ∈ s, β i) = ∑ i ∈ s, metricExteriorInnerAt g x α (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := inner_smul_right_lc g x 0 α 0
    rw [zero_smul, zero_mul] at h
    exact h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, metricExteriorInnerAt_symm,
      metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x (β a),
      metricExteriorInnerAt_symm g x (∑ i ∈ s, β i), ih]

private theorem sqrt_inner_add_le_lc (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (v + w) (v + w)) ≤
      Real.sqrt (metricExteriorInnerAt g x v v) + Real.sqrt (metricExteriorInnerAt g x w w) := by
  have ha := metricExteriorInnerAt_self_nonneg g x v
  have hb := metricExteriorInnerAt_self_nonneg g x w
  have hcs := metricExteriorInnerAt_sq_le g x v w
  have hc : metricExteriorInnerAt g x v w ≤
      Real.sqrt (metricExteriorInnerAt g x v v) * Real.sqrt (metricExteriorInnerAt g x w w) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : metricExteriorInnerAt g x (v + w) (v + w) =
      metricExteriorInnerAt g x v v + 2 * metricExteriorInnerAt g x v w +
        metricExteriorInnerAt g x w w := by
    rw [metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x v (v + w),
      metricExteriorInnerAt_symm g x w (v + w), metricExteriorInnerAt_add_left,
      metricExteriorInnerAt_add_left, metricExteriorInnerAt_symm g x w v]
    ring
  rw [Real.sqrt_le_left (by positivity), hexp]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem sqrt_inner_smul_lc (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (v : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (r • v) (r • v)) =
      |r| * Real.sqrt (metricExteriorInnerAt g x v v) := by
  rw [metricExteriorInnerAt_smul_left, inner_smul_right_lc, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private theorem sqrt_inner_sum_le_lc (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*}
    (s : Finset ι) (v : ι → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    Real.sqrt (metricExteriorInnerAt g x (∑ i ∈ s, v i) (∑ i ∈ s, v i)) ≤
      ∑ i ∈ s, Real.sqrt (metricExteriorInnerAt g x (v i) (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := sqrt_inner_smul_lc g x 0 (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    rw [zero_smul, abs_zero, zero_mul] at h
    rw [h]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (sqrt_inner_add_le_lc g x _ _).trans (add_le_add (le_refl _) ih)

end FibreNormHelpersLC

section LocalColumnAllN
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev lcolTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [lcolTangentContinuity (I := I) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance lcolComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance lcolFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance lcolMeasM : MeasurableSpace M := borel M
private local instance lcolBorelM : BorelSpace M := ⟨rfl⟩

/-- **Local cut-off Gaussian column, uniformly in the order `N`.** Under the hypotheses of
`exists_local_gaussianColumn_parametrix_P2P4Deg`, but with the coefficient residual identity for
every order `N`, one choice of centres `closure U`, cutoff `χ` and energy `e` serves all orders at
once. Besides (P2) and (P4') for every `N` and the residual bound for every `N ≥ 6`, it exports a
near-diagonal open set `W` on which the heat residual of the column is exactly its last source, and
an energy gap `c₀ ≤ e p q` off `W`. -/
theorem exists_local_gaussianColumn_allN
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ N : ℕ, ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
              (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (C z.1 a N) z.2 -
            K z.2 (C z.1 a N z.2)))
    (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[𝓝 p] 1) ∧ (∀ p ∈ closure U, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
        range χ ⊆ Icc 0 1 ∧
      ∃ (V : Set M) (e : M → M → ℝ), IsOpen V ∧ closure U ⊆ V ∧
        closure U ⊆ (chartAt H c).source ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
        (∀ p ∈ V, ∀ q, 0 ≤ e p q) ∧ (∀ p ∈ closure U, e p p = 0) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
          ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
        (∃ (W : Set (M × M)) (c₀ : ℝ), IsOpen W ∧ 0 < c₀ ∧
          (∀ p ∈ closure U, ∀ q, (p, q) ∉ W → c₀ ≤ e p q) ∧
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
              K z.2 (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e z.1)
                (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
            (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
              (rawBundleConnLap g ((LeviCivita g).alternating m)
                  (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
                K z.2 (χ z.2 ^ 2 • C z.1 a N z.2))) ∧
        (∀ N : ℕ, 6 ≤ N → ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U,
          ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
          let P := bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
          let Rq := ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e p q / (2 * s))) •
            ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
            (rawBundleConnLap g ((LeviCivita g).alternating m) P q - K q (P q))
          metricExteriorInnerAt g q Rq Rq ≤ A * s ^ 4) ∧
        ∀ N : ℕ,
        let P := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ) =>
          bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) →
          tsupport ψ ⊆ closure U → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ x : M,
          ∀ s ∈ Ioc (0 : ℝ) 1,
          ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          ∫ x, Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
        (∀ p ∈ closure U, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm I M m),
          Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (P p a s x)
              ∂riemannianVolumeMeasure (I := I) (M := M) g)
            (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p) (C p a 0 p)))) := by
  classical
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  obtain ⟨D₁, hD₁, hcD₁, hD₁B, hD₁c, hbound⟩ := exists_branchEnergy_ge_chart_sq g hEnorm B
  let D' : Set (M × M) := (D ∩ D₁) ∩ (univ ×ˢ (chartAt H c).source)
  have hD' : IsOpen D' := (hD.inter hD₁).inter (isOpen_univ.prod (chartAt H c).open_source)
  have hcD' : (c, c) ∈ D' := ⟨⟨hcD, hcD₁⟩, mem_univ _, mem_chart_source H c⟩
  have hD'B : D' ⊆ B.dom := fun z hz => hDB hz.1.1
  have hD'D : D' ⊆ D := fun z hz => hz.1.1
  have hC' : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D'} := fun j => (hC j).mono (fun z hz => hD'D hz)
  obtain ⟨U, hU, hcU, hUc, hzero, χ, hχ, hχc, hχ1, hrχ, hstar, hχD, U', e, hU', hUU', he, he0,
    hediag, heχ, W, K₁, K₂, c₀, hW, hK₁, hK₁W, hK₂, hcover, hdiagK, hc₀, hgap, hWD⟩ :=
    exists_jointGaussianColumnData B hD' hcD'
  obtain ⟨V₀, hV₀, hKV₀, -, hsm, -, -, -, -⟩ :=
    exists_jointCutoffCoefficientFormsDeg hD' C hC' hχ hχc hUc hχD
  let V : Set M := V₀ ∩ U'
  have hV : IsOpen V := hV₀.inter hU'
  have hUV : closure U ⊆ V := fun p hp => ⟨hKV₀ hp, hUU' hp⟩
  have hdiag : ∀ p ∈ closure U, (p, p) ∈ D' := fun p hp => (hWD (p, p) (hK₁W (hdiagK p hp))).1
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hslice : ∀ z ∈ D', ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ), ∀ j : ℕ,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ))) z.2 := by
    intro z hz a j
    have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) ∞
        (fun q : M => ((z.1, a), q)) := contMDiff_const.prodMk contMDiff_id
    have hg : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨w.2, C w.1.1 w.1.2 j w.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
        ((z.1, a), z.2) :=
      (hC' j).contMDiffAt ((hD'.preimage hπ.continuous).mem_nhds
        (show ((z.1, a), z.2) ∈
          (fun w : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (w.1.1, w.2)) ⁻¹' D' from hz))
    exact ContMDiffAt.comp (f := fun q : M => ((z.1, a), q)) z.2 hg hι.contMDiffAt
  have hresW := fun N : ℕ => jointGaussianColumn_cutoff_rawResidualDeg B hD'B C
    (fun q => K q) (Module.finrank ℝ E : ℝ) N (fun z hz a j _ => hslice z hz a j)
    (fun z hz a s hs => hR N z (hD'D hz) a s hs) hWD
  have hβ : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun j => (hsm 1 j).mono (fun z hz => ⟨⟨hz.1.1.1, mem_univ _⟩, mem_univ _⟩)
  have heQ : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ) => e ζ.1))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    he.comp hπ.contMDiffOn (fun z hz => ⟨hz.1.1.2, mem_univ _⟩)
  have he' : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) :=
    he.mono (fun z hz => ⟨hz.1.2, mem_univ _⟩)
  have hres3 : ∀ N : ℕ, 6 ≤ N → ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U,
      ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      let P := bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
        (fun j y => χ y ^ 2 • C p a j y) N s
      let Rq := ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e p q / (2 * s))) •
        ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
        (rawBundleConnLap g ((LeviCivita g).alternating m) P q - K q (P q))
      metricExteriorInnerAt g q Rq Rq ≤ A * s ^ 4 := by
    intro N hN r
    obtain ⟨A₁, hA₁, hbd⟩ := exists_bound_gaussianColumn_heatResidual_parameterDeg (K := K)
      (Q := M × (E [⋀^Fin m]→L[ℝ] ℝ)) (IQ := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))
      (e := fun ζ => e ζ.1) (β := fun ζ k q => χ q ^ 2 • C ζ.1 ζ.2 k q) (N := N)
      (KQ := closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r)
      (W := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' W)
      (K₁ := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₁)
      (K₂ := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₂)
      (d := (Module.finrank ℝ E : ℝ)) g
      (hV.prod isOpen_univ) heQ (fun j _ => hβ j)
      (hUc.prod (isCompact_closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r))
      (fun ζ hζ => ⟨hUV hζ.1, mem_univ _⟩)
      (fun ζ hζ q => he0 ζ.1 (hUU' hζ.1) q)
      (hW.preimage hπ.continuous) (hK₁.preimage hπ.continuous) (preimage_mono hK₁W)
      (hK₂.preimage hπ.continuous)
      (fun z hz => hcover (show (z.1.1, z.2) ∈ closure U ×ˢ (univ : Set M) from
        ⟨hz.1.1, mem_univ _⟩))
      hc₀ (fun z hz hzK => hgap (z.1.1, z.2) hz hzK.1) hd hN 0
      (fun z hz s hs => hresW N (z.1.1, z.2) hz z.1.2 s hs)
    exact ⟨A₁, hA₁, fun p hp a ha s hs q =>
      (hbd (p, a) ⟨hp, mem_closedBall_zero_iff.mpr ha⟩ s hs q).1⟩
  let κ := extChartAt I c
  let n : ℝ := Module.finrank ℝ E
  -- chart memberships
  have hUch : closure U ⊆ (chartAt H c).source := fun p hp => (hdiag p hp).2.2
  have hcUc : c ∈ closure U := subset_closure hcU
  have hχch : tsupport χ ⊆ (chartAt H c).source := fun q hq => (hχD c hcUc q hq).2.2
  -- quadratic energy lower bound on the compact set of pairs
  obtain ⟨c₁, hc₁, hc₁b⟩ := hbound (closure U ×ˢ tsupport χ) (hUc.prod hχc)
    (fun z hz => (hχD z.1 hz.1 z.2 hz.2).1.2)
  have hlow : ∀ p ∈ closure U, ∀ x ∈ tsupport χ, c₁ * ‖κ x - κ p‖ ^ 2 ≤ e p x := by
    intro p hp x hx
    rw [heχ p hp x hx]
    exact hc₁b (p, x) ⟨hp, hx⟩
  have hmain : ∀ N : ℕ,
      let P := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ) =>
        bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
          (fun j y => χ y ^ 2 • C p a j y) N s
      (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ : M → ℝ, Continuous ψ → (∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1) →
        tsupport ψ ⊆ closure U → ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ x : M,
        ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
          ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
      (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∀ s ∈ Ioc (0 : ℝ) 1,
        ∫ x, Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
          ∂riemannianVolumeMeasure (I := I) (M := M) g ≤ A) ∧
      (∀ p ∈ closure U, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (h : DifferentialForm I M m),
        Tendsto (fun s : ℝ => ∫ x, metricExteriorInnerAt g x (h x) (P p a s x)
            ∂riemannianVolumeMeasure (I := I) (M := M) g)
          (𝓝[>] 0) (𝓝 (metricExteriorInnerAt g p (h p) (C p a 0 p)))) := by
    intro N P
    let β := fun (p : M) (a : E [⋀^Fin m]→L[ℝ] ℝ) (j : ℕ) (y : M) => χ y ^ 2 • C p a j y
    have hPapply : ∀ p a s x, P p a s x =
        ((4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e p x / (2 * s))) •
          ∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x := fun _ _ _ _ => rfl
    -- coefficient bounds over a compact parameter set
    have hcoef : ∀ r : ℝ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ,
        ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
          Real.sqrt (metricExteriorInnerAt g x (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)
            (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)) ≤ A₀ := by
      intro r
      have hKQ : IsCompact ((closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r) ×ˢ
          (univ : Set M)) := (hUc.prod (isCompact_closedBall 0 r)).prod isCompact_univ
      have hsub : (closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r) ×ˢ (univ : Set M) ⊆
          (V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M) :=
        fun z hz => ⟨⟨hUV hz.1.1, mem_univ _⟩, mem_univ _⟩
      have hj : ∀ j : ℕ, ∃ Bj : ℝ, ∀ z ∈ (closure U ×ˢ Metric.closedBall
          (0 : E [⋀^Fin m]→L[ℝ] ℝ) r) ×ˢ (univ : Set M),
          ‖metricExteriorInnerAt g z.2 (β z.1.1 z.1.2 j z.2) (β z.1.1 z.1.2 j z.2)‖ ≤ Bj := by
        intro j
        have hcont := (contMDiffOn_metricExteriorInnerAt_partial (IP := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))
          g (α := fun (ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => β ζ.1 ζ.2 j y)
          (β := fun (ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => β ζ.1 ζ.2 j y) (hβ j) (hβ j)).continuousOn
        exact hKQ.exists_bound_of_continuousOn (hcont.mono hsub)
      choose Bj hBj using hj
      refine ⟨∑ k ∈ Finset.range (N + 1), Real.sqrt (max (Bj k) 0),
        Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _), ?_⟩
      intro p hp a ha s hs x
      refine (sqrt_inner_sum_le_lc g x _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
      rw [sqrt_inner_smul_lc]
      have hsk : |s ^ k| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hs.1.le k)]; exact pow_le_one₀ hs.1.le hs.2
      have hb := hBj k ((p, a), x) ⟨⟨hp, mem_closedBall_zero_iff.mpr ha⟩, mem_univ _⟩
      have hb' : metricExteriorInnerAt g x (β p a k x) (β p a k x) ≤ max (Bj k) 0 :=
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)).trans (le_max_left _ _)
      calc |s ^ k| * Real.sqrt (metricExteriorInnerAt g x (β p a k x) (β p a k x))
          ≤ 1 * Real.sqrt (max (Bj k) 0) :=
            mul_le_mul hsk (Real.sqrt_le_sqrt hb') (Real.sqrt_nonneg _) zero_le_one
        _ = _ := one_mul _
    -- pointwise Gaussian domination of the column
    have hdom : ∀ r : ℝ, ∀ A₀ : ℝ, 0 ≤ A₀ → (∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ,
        ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
          Real.sqrt (metricExteriorInnerAt g x (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)
            (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)) ≤ A₀) →
        ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
          Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x)) ≤
            A₀ * (if x ∈ tsupport χ then (4 * Real.pi * s) ^ (-n / 2) *
              Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2) else 0) := by
      intro r A₀ hA₀ hA p hp a ha s hs x
      have hs0 := hs.1
      rw [hPapply, sqrt_inner_smul_lc]
      have hG : 0 ≤ (4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e p x / (2 * s)) := by positivity
      rw [abs_of_nonneg hG]
      split_ifs with hx
      · have hel := hlow p hp x hx
        have hexp : Real.exp (-e p x / (2 * s)) ≤
            Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2) := by
          apply Real.exp_le_exp.mpr
          rw [neg_mul, neg_div, neg_le_neg_iff, div_mul_eq_mul_div,
            div_le_div_iff_of_pos_right (by positivity)]
          exact hel
        calc (4 * Real.pi * s) ^ (-n / 2) * Real.exp (-e p x / (2 * s)) *
              Real.sqrt (metricExteriorInnerAt g x (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x)
                (∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x))
            ≤ ((4 * Real.pi * s) ^ (-n / 2) * Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2)) * A₀ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (hA p hp a ha s hs x)
                (Real.sqrt_nonneg _) (by positivity)
          _ = _ := mul_comm _ _
      · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hz : ∑ k ∈ Finset.range (N + 1), s ^ k • β p a k x = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          simp only [β, hχx]
          simp
        rw [hz, mul_zero]
        have h0 := sqrt_inner_smul_lc g x 0 (0 : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
        rw [zero_smul, abs_zero, zero_mul] at h0
        rw [h0, mul_zero]
    refine ⟨?_, ?_, ?_⟩
    · -- (P2), integration over centres
      intro r
      obtain ⟨A₀, hA₀, hA⟩ := hcoef r
      obtain ⟨Cc, hCc, hCcb⟩ := exists_chart_gaussian_cutoff_integral_bound g c hUc hUch hc₁
      refine ⟨A₀ * Cc, mul_nonneg hA₀ hCc, ?_⟩
      intro ψ hψc hψ hψU a ha x s hs
      have hs0 := hs.1
      let F : M → ℝ := fun p => ψ p * ((4 * Real.pi * s) ^ (-n / 2) *
        Real.exp (-(c₁ / (2 * s)) * ‖κ p - κ x‖ ^ 2))
      have hFc : Continuous F := by
        apply continuous_mul_of_continuousOn_of_tsupport_subset (chartAt H c).open_source hψc _
          (hψU.trans hUch)
        apply continuousOn_const.mul
        apply Real.continuous_exp.comp_continuousOn
        apply continuousOn_const.mul
        apply ContinuousOn.pow
        apply ContinuousOn.norm
        apply ContinuousOn.sub _ continuousOn_const
        exact (continuousOn_extChartAt c).mono (by rw [extChartAt_source])
      have hFs : HasCompactSupport F := by
        apply hUc.of_isClosed_subset (isClosed_tsupport F)
        refine (closure_mono ?_).trans ((closure_mono (subset_tsupport ψ)).trans ?_)
        · intro p hp
          simp only [Function.mem_support, F] at hp ⊢
          intro h0; exact hp (by rw [h0, zero_mul])
        · exact closure_minimal hψU isClosed_closure
      have hFi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) :=
        hFc.integrable_of_hasCompactSupport hFs
      calc ∫ p, ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g
          ≤ ∫ p, A₀ * F p ∂riemannianVolumeMeasure (I := I) (M := M) g := by
            apply integral_mono_of_nonneg
            · exact Eventually.of_forall (fun p => mul_nonneg (hψ p).1 (Real.sqrt_nonneg _))
            · exact hFi.const_mul A₀
            · refine Eventually.of_forall (fun p => ?_)
              by_cases hψ0 : ψ p = 0
              · simp only [hψ0, zero_mul, F, mul_zero]; rfl
              · have hpU : p ∈ closure U :=
                  hψU (subset_tsupport ψ (by simpa [Function.mem_support] using hψ0))
                have h1 := hdom r A₀ hA₀ hA p hpU a ha s hs x
                have hψ1 := (hψ p).2
                have hψ00 := (hψ p).1
                simp only [F]
                split_ifs at h1 with hx
                · rw [norm_sub_rev] at h1
                  calc ψ p * Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
                      ≤ ψ p * (A₀ * ((4 * Real.pi * s) ^ (-n / 2) *
                          Real.exp (-(c₁ / (2 * s)) * ‖κ p - κ x‖ ^ 2))) :=
                        mul_le_mul_of_nonneg_left h1 hψ00
                    _ = _ := by ring
                · rw [mul_zero] at h1
                  have h0 : Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x)) = 0 :=
                    le_antisymm h1 (Real.sqrt_nonneg _)
                  rw [h0, mul_zero]; positivity
        _ = A₀ * ∫ p, F p ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
        _ ≤ A₀ * Cc := mul_le_mul_of_nonneg_left (hCcb ψ hψc hψ hψU (κ x) s hs0) hA₀
    · -- (P2), integration over points
      intro r
      obtain ⟨A₀, hA₀, hA⟩ := hcoef r
      obtain ⟨Kx, hKx, hχKx, hKxs⟩ := exists_compact_between hχc (chartAt H c).open_source hχch
      obtain ⟨ψ₀, hψ₀1, hψ₀0, -, hψ₀r⟩ := exists_continuous_one_zero_of_isCompact hχc
        isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hχKx)
      have hψ₀K : tsupport ψ₀ ⊆ Kx := by
        apply closure_minimal _ hKx.isClosed
        intro y hy
        by_contra hyK
        exact hy (hψ₀0 (fun h => hyK (interior_subset h)))
      obtain ⟨Cx, hCx, hCxb⟩ := exists_chart_gaussian_cutoff_integral_bound g c hKx hKxs hc₁
      refine ⟨A₀ * Cx, mul_nonneg hA₀ hCx, ?_⟩
      intro p hp a ha s hs
      have hs0 := hs.1
      let F : M → ℝ := fun x => ψ₀ x * ((4 * Real.pi * s) ^ (-n / 2) *
        Real.exp (-(c₁ / (2 * s)) * ‖κ x - κ p‖ ^ 2))
      have hFc : Continuous F := by
        apply continuous_mul_of_continuousOn_of_tsupport_subset (chartAt H c).open_source
          ψ₀.continuous _ (hψ₀K.trans hKxs)
        apply continuousOn_const.mul
        apply Real.continuous_exp.comp_continuousOn
        apply continuousOn_const.mul
        apply ContinuousOn.pow
        apply ContinuousOn.norm
        apply ContinuousOn.sub _ continuousOn_const
        exact (continuousOn_extChartAt c).mono (by rw [extChartAt_source])
      have hFs : HasCompactSupport F := by
        apply hKx.of_isClosed_subset (isClosed_tsupport F)
        refine (closure_mono ?_).trans hψ₀K
        intro y hy
        simp only [Function.mem_support, F] at hy ⊢
        intro h0; exact hy (by rw [h0, zero_mul])
      have hFi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) :=
        hFc.integrable_of_hasCompactSupport hFs
      calc ∫ x, Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x))
            ∂riemannianVolumeMeasure (I := I) (M := M) g
          ≤ ∫ x, A₀ * F x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
            apply integral_mono_of_nonneg
            · exact Eventually.of_forall (fun x => Real.sqrt_nonneg _)
            · exact hFi.const_mul A₀
            · refine Eventually.of_forall (fun x => ?_)
              have h1 := hdom r A₀ hA₀ hA p hp a ha s hs x
              simp only [F]
              split_ifs at h1 with hx
              · rw [hψ₀1 hx, Pi.one_apply, one_mul]; exact h1
              · rw [mul_zero] at h1
                have h0 : Real.sqrt (metricExteriorInnerAt g x (P p a s x) (P p a s x)) = 0 :=
                  le_antisymm h1 (Real.sqrt_nonneg _)
                rw [h0]
                have := (hψ₀r x).1
                positivity
        _ = A₀ * ∫ x, F x ∂riemannianVolumeMeasure (I := I) (M := M) g := integral_const_mul _ _
        _ ≤ A₀ * Cx := mul_le_mul_of_nonneg_left
            (hCxb ψ₀ ψ₀.continuous (fun x => hψ₀r x) hψ₀K (κ p) s hs0) hA₀
    · -- (P4'), pointwise weak initial condition
      intro p hp a h
      obtain ⟨V', hV', hKV', -, hsm', -⟩ :=
        exists_jointCutoffCoefficientFormsDeg hD' C hC' hχ hχc hUc hχD
      let A : ℕ → M → ℝ := fun j x =>
        metricExteriorInnerAt g x (h x) (χ x ^ (0 + 1) • C p a j x)
      have hA : ∀ k ≤ N, Continuous (A k) := by
        intro k _
        have hh : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
            (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
            (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, h z.2⟩ :
              TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
            ((V' ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
          (h.contMDiff.comp contMDiff_snd).contMDiffOn
        have hj := contMDiffOn_metricExteriorInnerAt_partial
          (IP := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) g
          (α := fun (_ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => h y)
          (β := fun (ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ)) y => χ y ^ (0 + 1) • C ζ.1 ζ.2 k y) hh (hsm' 0 k)
        have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) ∞
            (fun x : M => ((p, a), x)) := contMDiff_const.prodMk contMDiff_id
        exact (hj.comp_contMDiff hι (fun x => ⟨⟨hKV' hp, mem_univ _⟩, mem_univ _⟩)).continuous
      have hlim := IndexTheory.Analysis.tendsto_integral_branch_gaussian_smul_polynomial
        (B.fixed p) N χ A hχ.continuous hχc (hχ1 p hp).self_of_nhds (hstar p hp) hA
      have hA0 : A 0 p = metricExteriorInnerAt g p (h p) (C p a 0 p) := by
        simp only [A, (hχ1 p hp).self_of_nhds, Pi.one_apply, one_pow, one_smul]
      rw [hA0] at hlim
      refine hlim.congr' (Eventually.of_forall (fun s => ?_))
      apply integral_congr_ae
      refine Eventually.of_forall (fun y => ?_)
      symm
      change metricExteriorInnerAt g y (h y) (P p a s y) = _
      rw [hPapply, inner_smul_right_lc, inner_sum_right_lc]
      simp only [inner_smul_right_lc, β, A, smul_eq_mul, Finset.mul_sum]
      by_cases hy : y ∈ tsupport χ
      · rw [heχ p hp y hy]
        apply Finset.sum_congr rfl
        intro k _
        simp only [n, zero_add, pow_one]
        ring
      · have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [hχy]

  refine ⟨U, hU, hcU, hUc, fun p hp => hD'D (hdiag p hp), χ, hχ, hχc, hχ1,
    fun p hp q hq => hD'D (hχD p hp q hq), hrχ, V, e, hV, hUV, hUch, he',
    fun p hp q => he0 p hp.2 q, hediag, hβ, ⟨W, c₀, hW, hc₀, ?_, fun N => hresW N⟩, hres3, hmain⟩
  intro p hp q hq
  rcases hcover (show (p, q) ∈ closure U ×ˢ (univ : Set M) from ⟨hp, mem_univ q⟩) with h1 | h2
  · exact absurd (hK₁W h1) hq
  · exact hgap (p, q) h2 hp

end LocalColumnAllN

end EllReg

end IndexTheory
