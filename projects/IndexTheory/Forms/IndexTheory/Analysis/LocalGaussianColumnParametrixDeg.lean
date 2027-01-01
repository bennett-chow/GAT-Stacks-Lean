import IndexTheory.Analysis.JointGaussianColumnResidualDeg
import IndexTheory.Analysis.GaussianColumnResidualBoundDeg

/-!
# Local Gaussian-column parametrix with uniform residual bound (any degree)

Near a diagonal point `(c, c)`, a jointly smooth family `C p a j` of degree-`m` heat coefficients
whose uncut Gaussian polynomial has exactly its last source as residual for the heat generator
`L = rawBundleConnLap (LC.alternating m) − K` gives a cut-off Gaussian column
`G p a s = bundleGaussianPolynomial n (e p) (χ² • C p a ·) N s`, jointly smooth in the centre,
whose heat residual satisfies `|R|² ≤ A s⁴` uniformly over centres near `c`, bounded inputs,
`0 < s ≤ 1` and all points (for `N ≥ 6`, `n ≤ 4`).
-/

noncomputable section

namespace IndexTheory


section LocalParametrixDeg
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev localParametrixTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [localParametrixTangentContinuity (I := I) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance localParametrixComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance localParametrixFD : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- **Local cut-off Gaussian column with a uniform residual bound.** Let `B` be a diagonal inverse
branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an open set of pairs in its domain, and
`C p a j` degree-`m` coefficient sections, jointly smooth in `((p, a), q)` for `(p, q) ∈ D`, whose
uncut Gaussian polynomial with the branch energy of `B.fixed p` has exactly its last source as heat
residual for `L = rawBundleConnLap (LC.alternating m) − K`. Then for `N ≥ 6` and `dim M ≤ 4` there
are an open `U ∋ c` with compact closure, a cutoff `χ` equal to one near every centre of
`closure U`, an open `V ⊇ closure U` and an energy `e`, jointly smooth on `V × M`, vanishing on the
diagonal over `closure U` and equal to the branch energy on the support of `χ`, such that the
cut-off coefficients `χ² • C p a j` are jointly smooth
over `V` and, for every radius `r`, one constant bounds the heat residual of the cut-off Gaussian
column: `|R|² ≤ A s⁴` for all centres in `closure U`, inputs `‖a‖ ≤ r`, `0 < s ≤ 1` and points. -/
theorem exists_local_gaussianColumn_residual_boundDeg_rate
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
    (N : ℕ)
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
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
    (rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      (∀ p ∈ closure U, (0 : E) ∈ (B.fixed p).hom.source) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[𝓝 p] 1) ∧ range χ ⊆ Icc 0 1 ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
          S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S) ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
      ∃ (V : Set M) (e : M → M → ℝ), IsOpen V ∧ closure U ⊆ V ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
        (∀ p ∈ V, ∀ q, 0 ≤ e p q) ∧ (∀ p ∈ closure U, e p p = 0) ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, e p q = branchEnergy g (B.fixed p) q) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
          ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
          let P := bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
          let Rq := ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e p q / (2 * s))) •
            ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
            (rawBundleConnLap g ((LeviCivita g).alternating m) P q - K q (P q))
          metricExteriorInnerAt g q Rq Rq ≤ A * s ^ (2 * rate + 4)) ∧
        ∀ r c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)
          let Rf : ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ := fun q =>
            ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                Real.exp (-e p q / (2 * s))) •
              ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                  (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
                ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
              L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
                (fun j y => χ y ^ 2 • C p a j y) N s) q
          let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            c₁ • σ x - L σ x
          ∀ q : M, metricExteriorInnerAt g q ((Λ₀^[2]) Rf q) ((Λ₀^[2]) Rf q) ≤ A * s ^ (2 * rate) := by
  obtain ⟨U, hU, hcU, hUc, hzero, χ, hχ, hχc, hχ1, hrχ, hstar, hχD, U', e, hU', hUU', he, he0,
    hediag, heχ, W, K₁, K₂, c₀, hW, hK₁, hK₁W, hK₂, hcover, hdiagK, hc₀, hgap, hWD⟩ :=
    exists_jointGaussianColumnData B hD hcD
  obtain ⟨V, hV, hKV, -, hsm, -, -, -, -⟩ :=
    exists_jointCutoffCoefficientFormsDeg hD C hC hχ hχc hUc hχD
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hslice : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ), ∀ j ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ))) z.2 := by
    intro z hz a j _
    have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) ∞
        (fun q : M => ((z.1, a), q)) := contMDiff_const.prodMk contMDiff_id
    have hg : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨w.2, C w.1.1 w.1.2 j w.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
        ((z.1, a), z.2) :=
      (hC j).contMDiffAt ((hD.preimage hπ.continuous).mem_nhds
        (show ((z.1, a), z.2) ∈
          (fun w : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (w.1.1, w.2)) ⁻¹' D from hz))
    exact ContMDiffAt.comp (f := fun q : M => ((z.1, a), q)) z.2 hg hι.contMDiffAt
  have hresW := jointGaussianColumn_cutoff_rawResidualDeg B hDB C (fun q => K q)
    (Module.finrank ℝ E : ℝ) N hslice (fun z hz a s hs => hR z hz a s hs) hWD
  have hβQ : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun j => (hsm 1 j).mono (fun z hz => ⟨⟨hz.1.1.1, mem_univ _⟩, mem_univ _⟩)
  have heQ : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun ζ : M × (E [⋀^Fin m]→L[ℝ] ℝ) => e ζ.1))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    he.comp hπ.contMDiffOn (fun z hz => ⟨hz.1.1.2, mem_univ _⟩)
  refine ⟨U, hU, hcU, hUc, fun p hp => (hWD (p, p) (hK₁W (hdiagK p hp))).1, hzero, χ, hχ, hχc,
    hχ1, hrχ, hstar, hχD, V ∩ U', e, hV.inter hU', fun p hp => ⟨hKV hp, hUU' hp⟩,
    he.mono (fun z hz => ⟨hz.1.2, mem_univ _⟩), fun p hp q => he0 p hp.2 q, hediag, heχ,
    fun j => (hβQ j).mono (fun z hz => hz), fun r => ?_, fun r c₁ => ?_⟩
  · obtain ⟨A₁, hA₁, hbd⟩ := exists_bound_gaussianColumn_heatResidual_parameter_rate (K := K)
      (Q := M × (E [⋀^Fin m]→L[ℝ] ℝ)) (IQ := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))
      (e := fun ζ => e ζ.1) (β := fun ζ k q => χ q ^ 2 • C ζ.1 ζ.2 k q) (N := N)
      (KQ := closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r)
      (W := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' W)
      (K₁ := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₁)
      (K₂ := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₂)
      (d := (Module.finrank ℝ E : ℝ)) g
      ((hV.inter hU').prod isOpen_univ) heQ (fun j _ => hβQ j)
      (hUc.prod (isCompact_closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r))
      (fun ζ hζ => ⟨⟨hKV hζ.1, hUU' hζ.1⟩, mem_univ _⟩)
      (fun ζ hζ q => he0 ζ.1 (hUU' hζ.1) q)
      (hW.preimage hπ.continuous) (hK₁.preimage hπ.continuous) (preimage_mono hK₁W)
      (hK₂.preimage hπ.continuous)
      (fun z hz => hcover (show (z.1.1, z.2) ∈ closure U ×ˢ (univ : Set M) from
        ⟨hz.1.1, mem_univ _⟩))
      hc₀ (fun z hz hzK => hgap (z.1.1, z.2) hz hzK.1) hd rate hN 0
      (fun z hz s hs => hresW (z.1.1, z.2) hz z.1.2 s hs)
    exact ⟨A₁, hA₁, fun p hp a ha s hs q =>
      (hbd (p, a) ⟨hp, mem_closedBall_zero_iff.mpr ha⟩ s hs q).1⟩
  · obtain ⟨A₁, hA₁, hbd⟩ := exists_bound_gaussianColumn_heatResidual_parameter_rate (K := K)
      (Q := M × (E [⋀^Fin m]→L[ℝ] ℝ)) (IQ := I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ))
      (e := fun ζ => e ζ.1) (β := fun ζ k q => χ q ^ 2 • C ζ.1 ζ.2 k q) (N := N)
      (KQ := closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r)
      (W := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' W)
      (K₁ := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₁)
      (K₂ := (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₂)
      (d := (Module.finrank ℝ E : ℝ)) g
      ((hV.inter hU').prod isOpen_univ) heQ (fun j _ => hβQ j)
      (hUc.prod (isCompact_closedBall (0 : E [⋀^Fin m]→L[ℝ] ℝ) r))
      (fun ζ hζ => ⟨⟨hKV hζ.1, hUU' hζ.1⟩, mem_univ _⟩)
      (fun ζ hζ q => he0 ζ.1 (hUU' hζ.1) q)
      (hW.preimage hπ.continuous) (hK₁.preimage hπ.continuous) (preimage_mono hK₁W)
      (hK₂.preimage hπ.continuous)
      (fun z hz => hcover (show (z.1.1, z.2) ∈ closure U ×ˢ (univ : Set M) from
        ⟨hz.1.1, mem_univ _⟩))
      hc₀ (fun z hz hzK => hgap (z.1.1, z.2) hz hzK.1) hd rate hN c₁
      (fun z hz s hs => hresW (z.1.1, z.2) hz z.1.2 s hs)
    exact ⟨A₁, hA₁, fun p hp a ha s hs q =>
      (hbd (p, a) ⟨hp, mem_closedBall_zero_iff.mpr ha⟩ s hs q).2⟩


/-- The order-zero specialization of the rate-preserving local construction. -/
theorem exists_local_gaussianColumn_residual_boundDeg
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
    (N : ℕ)
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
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
    (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      (∀ p ∈ closure U, (0 : E) ∈ (B.fixed p).hom.source) ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        (∀ p ∈ closure U, χ =ᶠ[𝓝 p] 1) ∧ range χ ⊆ Icc 0 1 ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, ∃ S : Set E, IsOpen S ∧ StarConvex ℝ 0 S ∧
          S ⊆ (B.fixed p).hom.source ∧ q ∈ (B.fixed p).dom ∩ (B.fixed p).inv ⁻¹' S) ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
      ∃ (V : Set M) (e : M → M → ℝ), IsOpen V ∧ closure U ⊆ V ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (V ×ˢ univ) ∧
        (∀ p ∈ V, ∀ q, 0 ≤ e p q) ∧ (∀ p ∈ closure U, e p p = 0) ∧
        (∀ p ∈ closure U, ∀ q ∈ tsupport χ, e p q = branchEnergy g (B.fixed p) q) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
          ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
        (∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
          let P := bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
            (fun j y => χ y ^ 2 • C p a j y) N s
          let Rq := ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e p q / (2 * s))) •
            ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
            (rawBundleConnLap g ((LeviCivita g).alternating m) P q - K q (P q))
          metricExteriorInnerAt g q Rq Rq ≤ A * s ^ 4) ∧
        ∀ r c₁ : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ closure U, ∀ a : E [⋀^Fin m]→L[ℝ] ℝ, ‖a‖ ≤ r →
          ∀ s ∈ Ioc (0 : ℝ) 1,
          let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)
          let Rf : ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ := fun q =>
            ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
                Real.exp (-e p q / (2 * s))) •
              ((e p q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                  (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • C p a k q)) +
                ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • C p a k q)) -
              L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e p)
                (fun j y => χ y ^ 2 • C p a j y) N s) q
          let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
            c₁ • σ x - L σ x
          ∀ q : M, metricExteriorInnerAt g q ((Λ₀^[2]) Rf q) ((Λ₀^[2]) Rf q) ≤ A := by
  simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, mul_one] using
    exists_local_gaussianColumn_residual_boundDeg_rate g hEnorm B hD hcD hDB K C hC N hR 0 hN hd

end LocalParametrixDeg

end IndexTheory
