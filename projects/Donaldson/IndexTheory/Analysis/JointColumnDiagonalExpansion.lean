import IndexTheory.Analysis.GaussianColumnResidualBoundParameter
import IndexTheory.Analysis.BranchColumnRemainder
import IndexTheory.Geometry.JointGaussianColumnData
import IndexTheory.Analysis.JointCutoffCoefficientForms
import IndexTheory.Analysis.JointGaussianColumnResidual

/-! # The centre-uniform diagonal column expansion for a jointly smooth coefficient family

Let `B` be a diagonal inverse branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an
open set of pairs inside the domain of `B`, and `C p a j` a family of two-form coefficient
sections, jointly smooth in `((p, a), q)` over `D`, whose uncut Gaussian polynomial with the
branch energy of `B.fixed p` has exactly its last source as heat residual on `D`.

* `exists_uniform_twoFormHeatKernel_diagonal_column_expansion`: there is a neighbourhood
  `U` of `c` such that for every radius `r` the two-form heat kernel on the diagonal satisfies
  `|K(t, p, p) (C p a 0 p) - (4πt)^(-n/2) Σ_{j ≤ N} t^j C p a j p| ≤ A t` for `0 < t ≤ 1`,
  uniformly in the centre `p ∈ U` and the input `‖a‖ ≤ r`.

The proof glues the centre-uniform geometric data `exists_jointGaussianColumnData`, the global
cut-off forms `exists_jointCutoffCoefficientForms`, the exact residual of the cut-off column
`jointGaussianColumn_cutoff_rawResidual`, the residual bounds over the compact parameter
family `closure U ×ˢ closedBall 0 r` (`exists_bound_gaussianColumn_heatResidual_parameter`),
and the per-centre column theorem
`exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound`.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.Analysis

section Uniform
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev jointColumnTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [jointColumnTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Per-centre diagonal expansion from raw residual bounds.** The per-centre column theorem
evaluated at the centre, with the residual bounds in the raw form produced by the residual
bound theorems, for coefficient sections `b k` which are the values of the forms `β k`. -/
private theorem exists_centre_diagonal_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (hEnorm : IsMetricNorm g) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : M) (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ),
      Continuous χ → χ p = 1 →
      (∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
        U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) →
      ∀ (e : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ e →
      (∀ y ∈ tsupport χ, e y = branchEnergy g B y) → e p = 0 →
      ∀ (α β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ j ≤ N, ∀ y, β j y = χ y • α j y) →
      ∀ (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ), (∀ k x, β k x = b k x) →
      ∀ (A₁ : ℝ),
      (let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x)
        let R := fun (s : ℝ) (q : M) =>
          ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e q / (2 * s))) •
            ((e q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
            L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e b N s) q
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
        ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M,
          metricExteriorInnerAt g q (R s q) (R s q) ≤ A₁ * s ^ 4 ∧
          metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p (α 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • b j p)
          (twoFormHeatKernel g o t ht p p (α 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • b j p) ≤
        (C₀ * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound g o hEnorm
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE hep α β N hβ b hb A₁ hA t ht ht1 => ?_⟩
  have hbeq : b = fun k x => β k x := funext fun k => funext fun x => (hb k x).symm
  subst hbeq
  have hk := h p B χ hχ hχp hs e he hE α β N hβ A₁ (fun s hs q => (hA s hs q).1)
    (fun s hs q => (hA s hs q).2) t ht ht1 p
  have hcentre : gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N t p =
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
        ∑ j ∈ Finset.range (N + 1), t ^ j • β j p := by
    rw [gaussianColumnForm_apply]
    change ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-e p / (2 * t))) • ∑ k ∈ Finset.range (N + 1), t ^ k • β k p = _
    rw [hep, neg_zero, zero_div, Real.exp_zero, mul_one]
  rw [hcentre] at hk
  exact hk

/-- The centre-uniform expansion, with the residual bound over a compact parameter family
as a hypothesis. -/
private theorem exists_uniform_expansion_of_parameter_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (N : ℕ)
    (hRPB : ∀ (Q₀ : Set (M × (E [⋀^Fin 2]→L[ℝ] ℝ))), IsOpen Q₀ →
      ∀ (e : M × (E [⋀^Fin 2]→L[ℝ] ℝ) → M → ℝ),
      ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)) →
      ∀ (β : M × (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ j ≤ N, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, β z.1 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
        (Q₀ ×ˢ (univ : Set M))) →
      ∀ (KQ : Set (M × (E [⋀^Fin 2]→L[ℝ] ℝ))), IsCompact KQ → KQ ⊆ Q₀ →
      (∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q) →
      ∀ (W K₁ K₂ : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M)), IsOpen W → IsClosed K₁ →
      K₁ ⊆ W → IsClosed K₂ → KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂ →
      ∀ (c₀ : ℝ), 0 < c₀ → (∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) →
      let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
        rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x)
      let R := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) (s : ℝ) (q : M) =>
        ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e ζ q / (2 * s))) •
          ((e ζ q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
              (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
          L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e ζ) (β ζ) N s) q
      let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
      (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) • L (β z.1 N) z.2) →
      ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
        metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ 4 ∧
        metricExteriorInnerAt g q ((Λ₀^[2]) (R ζ s) q) ((Λ₀^[2]) (R ζ s) q) ≤ A) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          (twoFormHeatKernel g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p) ≤ (A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hcol⟩ := exists_centre_diagonal_expansion g o hEnorm
  obtain ⟨U, hU, hcU, hUc, -, χ, hχ, hχc, hχ1, -, hstar, hχD, U', e, hU', hUU', he, he0,
    hediag, heχ, W, K₁, K₂, c₀, hW, hK₁, hK₁W, hK₂, hcover, hdiagK, hc₀, hgap, hWD⟩ :=
    exists_jointGaussianColumnData B hD hcD
  obtain ⟨V, hV, hKV, -, hsm, α, β, hα, hβ⟩ :=
    exists_jointCutoffCoefficientForms hD C hC hχ hχc hUc hχD
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hslice : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ), ∀ j ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) z.2 := by
    intro z hz a j _
    have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) ∞
        (fun q : M => ((z.1, a), q)) := contMDiff_const.prodMk contMDiff_id
    have hg : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨w.2, C w.1.1 w.1.2 j w.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
        ((z.1, a), z.2) :=
      (hC j).contMDiffAt ((hD.preimage hπ.continuous).mem_nhds
        (show ((z.1, a), z.2) ∈
          (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (w.1.1, w.2)) ⁻¹' D from hz))
    exact ContMDiffAt.comp (f := fun q : M => ((z.1, a), q)) z.2 hg hι.contMDiffAt
  have hresW := jointGaussianColumn_cutoff_rawResidual B hDB C (Module.finrank ℝ E : ℝ) N
    hslice (fun z hz a s hs => hR z hz a N s hs) hWD
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [o.dimension_eq]
    norm_num
  refine ⟨U, hU, hcU, hUc, fun p hp => (hWD (p, p) (hK₁W (hdiagK p hp))).1, fun r => ?_⟩
  have heQ : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ) => e ζ.1))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    he.comp hπ.contMDiffOn (fun z hz => ⟨hz.1.1.2, mem_univ _⟩)
  have hβQ : ∀ j ≤ N, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun j _ => (hsm 1 j).mono (fun z hz => ⟨⟨hz.1.1.1, mem_univ _⟩, mem_univ _⟩)
  obtain ⟨A₁, -, hbd⟩ := hRPB ((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ)))
    ((hV.inter hU').prod isOpen_univ) (fun ζ => e ζ.1) heQ
    (fun ζ k q => χ q ^ 2 • C ζ.1 ζ.2 k q) hβQ
    (closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r)
    (hUc.prod (isCompact_closedBall 0 r))
    (fun ζ hζ => ⟨⟨hKV hζ.1, hUU' hζ.1⟩, mem_univ _⟩)
    (fun ζ hζ q => he0 ζ.1 (hUU' hζ.1) q)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' W)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₁)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₂)
    (hW.preimage hπ.continuous) (hK₁.preimage hπ.continuous) (preimage_mono hK₁W)
    (hK₂.preimage hπ.continuous)
    (fun z hz => hcover (show (z.1.1, z.2) ∈ closure U ×ˢ (univ : Set M) from
      ⟨hz.1.1, mem_univ _⟩))
    c₀ hc₀ (fun z hz hzK => hgap (z.1.1, z.2) hz hzK.1)
    (fun z hz s hs => hresW (z.1.1, z.2) hz z.1.2 s hs)
  refine ⟨C₀ * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
    A₁), mul_nonneg hC₀ (Real.sqrt_nonneg _), fun p hp a ha t ht ht1 => ?_⟩
  have hpc : p ∈ closure U := subset_closure hp
  have hpV : p ∈ V := hKV hpc
  have hχp : χ p = 1 := (hχ1 p hpc).self_of_nhds
  have hep : ContMDiff I 𝓘(ℝ, ℝ) ∞ (e p) := by
    have hι : ContMDiff I (I.prod I) ∞ (fun q : M => (p, q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp
      (he.comp hι.contMDiffOn (fun q _ => ⟨hUU' hpc, mem_univ q⟩))
  have h := hcol p (B.fixed p) χ hχ.continuous hχp (hstar p hpc) (e p) hep (heχ p hpc)
    (hediag p hpc) (α p a) (β p a) N
    (fun j _ y => by rw [hβ p hpV a j y, hα p hpV a j y, smul_smul, pow_two])
    (fun k q => χ q ^ 2 • C p a k q) (fun k x => hβ p hpV a k x) A₁
    (hbd (p, a) ⟨hpc, mem_closedBall_zero_iff.mpr ha⟩) t ht ht1
  have h0 : α p a 0 p = C p a 0 p := by
    rw [hα p hpV a 0 p, hχp, one_smul]
  have hsum : ∑ j ∈ Finset.range (N + 1), t ^ j • (χ p ^ 2 • C p a j p) =
      ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p :=
    Finset.sum_congr rfl fun j _ => by rw [hχp, one_pow, one_smul]
  have hX : twoFormHeatKernel g o t ht p p (α p a 0 p) -
        ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
          ∑ j ∈ Finset.range (N + 1), t ^ j • (χ p ^ 2 • C p a j p) =
      twoFormHeatKernel g o t ht p p (C p a 0 p) -
        ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
          ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p := by
    rw [h0, hsum]
  rw [← hX]
  exact h

/-- **Centre-uniform diagonal column expansion of the two-form heat kernel.** Let `B` be a
diagonal inverse branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an open set of pairs
inside the domain of `B`, and `C p a j` a family of two-form coefficient sections, jointly smooth
in `((p, a), q)` for `(p, q) ∈ D`, whose uncut Gaussian polynomial of every order with the
branch energy of `B.fixed p` has exactly its last source `-(4πs)^(-n/2) exp(-E/(2s)) s^N L (C p a N)`
as heat residual on `D`. Then for `N ≥ 6` there is an open neighbourhood `U` of `c` with compact
closure, with `(p, p) ∈ D` for `p ∈ closure U`, such that for every radius `r` there is one
constant `A` with `|K(t, p, p) (C p a 0 p) - (4πt)^(-n/2) Σ_{j ≤ N} t^j C p a j p| ≤ A t` in the
fibre metric at `p`, for all centres `p ∈ U`, all inputs `‖a‖ ≤ r` and all `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_diagonal_column_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (N : ℕ) (hN : 6 ≤ N) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          (twoFormHeatKernel g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p) ≤ (A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [o.dimension_eq]
    norm_num
  exact exists_uniform_expansion_of_parameter_bound g o hEnorm B hD hcD hDB C hC hR N
    (fun _ hQ₀ _ he _ hβ _ hKQ hKQ₀ he0 _ _ _ hW hK₁ hK₁W hK₂ hcover _ hc₀ hgap =>
      exists_bound_gaussianColumn_heatResidual_parameter
        (Q := M × (E [⋀^Fin 2]→L[ℝ] ℝ)) (IQ := I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) g hQ₀ he hβ
        hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap (d := (Module.finrank ℝ E : ℝ)) hd hN
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))

end Uniform

end IndexTheory.Analysis
