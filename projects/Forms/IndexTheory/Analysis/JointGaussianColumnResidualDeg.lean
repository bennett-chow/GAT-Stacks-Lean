import IndexTheory.Geometry.RadialGaussianColumnData
import IndexTheory.Geometry.JointGaussianColumnData
import DifferentialGeometry.Bundle.Section
import DifferentialGeometry.Tensor.Exterior.Defs

/-!
# Degree-generic cut-off coefficient forms and cut-off Gaussian column residuals

Degree-`m` versions (with an arbitrary smooth potential `K`) of
`IndexTheory.Analysis.JointCutoffCoefficientForms` and `IndexTheory.JointGaussianColumnResidual`:
global cut-off forms of a jointly smooth coefficient family, and the exact raw residual of the
cut-off joint Gaussian column near the diagonal, for the heat generator `rawBundleConnLap − K`.
-/

noncomputable section

namespace IndexTheory


section JointCutoffCoefficientFormsDeg
open Bundle Manifold Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology


/-- The closed support of a positive power of a function lies in the closed
support of the function. -/
private theorem tsupport_pow_subsetDeg {X : Type*} [TopologicalSpace X] (χ : X → ℝ) {n : ℕ}
    (hn : n ≠ 0) : tsupport (fun q => χ q ^ n) ⊆ tsupport χ := by
  apply closure_mono
  intro y hy h0
  apply hy
  change χ y ^ n = 0
  rw [h0, zero_pow hn]

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A coefficient family which is jointly smooth over an open set `D` of pairs
stays jointly smooth, over all base points `p ∈ V`, after multiplication by a
smooth function of `q` whose closed support is carried into `D` by `V`. -/
private theorem contMDiffOn_cutoff_smul_jointDeg {D : Set (M × M)} (hD : IsOpen D)
    (c : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (hc : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, c z.1.1 z.1.2 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {V : Set M}
    (hVD : ∀ p ∈ V, ∀ q ∈ tsupport ψ, (p, q) ∈ D) :
    ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, ψ z.2 • c z.1.1 z.1.2 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) := by
  intro z hz
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hU : IsOpen {z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M | (z.1.1, z.2) ∈ D} :=
    hD.preimage hπ.continuous
  have hψlift : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => ψ z.2) := hψ.comp contMDiff_snd
  apply ContMDiffAt.contMDiffWithinAt
  by_cases hq : z.2 ∈ tsupport ψ
  · exact hψlift.contMDiffAt.smul_bundle
      (hc.contMDiffAt (hU.mem_nhds (hVD z.1.1 hz.1.1 z.2 hq)))
  · have hzero : ∀ᶠ w in 𝓝 z, ψ w.2 = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hq).comp_tendsto continuous_snd.continuousAt
    have h0 : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M =>
          (⟨w.2, 0⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
            (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ))) z :=
      (contMDiff_zeroSection ℝ
        (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)).contMDiffAt.comp z contMDiffAt_snd
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with w hw
    simp only [hw, zero_smul]

/-- A family which is jointly smooth over `(V ×ˢ univ) ×ˢ univ` has globally
smooth slices at every base point of `V`. -/
private theorem contMDiff_slice_of_joint
    (S : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    {V : Set M}
    (hS : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, S z.1.1 z.1.2 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)))
    {p : M} (hp : p ∈ V) (a : E [⋀^Fin m]→L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun q : M => (⟨q, S p a q⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ))) := by
  have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I) ∞
      (fun q : M => ((p, a), q)) := contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp
    (hS.comp hι.contMDiffOn (fun q _ => ⟨⟨hp, mem_univ a⟩, mem_univ q⟩))

/-- A family of sections whose slices at the base points of `V` are globally
smooth is the family of values of global smooth degree-`m` forms over `V`. -/
private theorem exists_forms_of_contMDiff_slicesDeg {V : Set M}
    (S : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (hS : ∀ p ∈ V, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (j : ℕ),
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q : M => (⟨q, S p a j q⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))) :
    ∃ α : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → DifferentialForm I M m,
      ∀ p ∈ V, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (j : ℕ) (q : M), α p a j q = S p a j q := by
  classical
  refine ⟨fun p a j => if hp : p ∈ V then ⟨fun q => S p a j q, hS p hp a j⟩ else 0,
    fun p hp a j q => ?_⟩
  have h : (if hp : p ∈ V then
      (⟨fun q => S p a j q, hS p hp a j⟩ : DifferentialForm I M m) else 0) =
      ⟨fun q => S p a j q, hS p hp a j⟩ := dite_eq_left hp
  exact congrArg (fun s : DifferentialForm I M m => s q) h

/-- **Global cut-off forms of a jointly smooth coefficient family.** If the
coefficients `C p a j` are jointly smooth over the open set `D` of pairs and the
compact set `Kc` of base points satisfies `Kc ×ˢ tsupport χ ⊆ D` for a smooth
compactly supported cutoff `χ`, then on an open neighbourhood `V` of `Kc` all
cut-off coefficients `χ ^ (r + 1) • C p a j` are jointly smooth, and
`χ • C p a j`, `χ ^ 2 • C p a j` are global smooth degree-`m` forms. -/
theorem exists_jointCutoffCoefficientFormsDeg
    {D : Set (M × M)} (hD : IsOpen D)
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    {Kc : Set M} (hKc : IsCompact Kc) (hKD : ∀ p ∈ Kc, ∀ q ∈ tsupport χ, (p, q) ∈ D) :
    ∃ V : Set M, IsOpen V ∧ Kc ⊆ V ∧ (∀ p ∈ V, ∀ q ∈ tsupport χ, (p, q) ∈ D) ∧
      (∀ r j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M =>
          (⟨z.2, χ z.2 ^ (r + 1) • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
              (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M))) ∧
      ∃ α β : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → DifferentialForm I M m,
        (∀ p ∈ V, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (j : ℕ) (q : M),
          α p a j q = χ q • C p a j q) ∧
        (∀ p ∈ V, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (j : ℕ) (q : M),
          β p a j q = χ q ^ 2 • C p a j q) := by
  obtain ⟨V, V', hV, -, hKV, hχV', hVV'⟩ :=
    generalized_tube_lemma hKc hχc.isCompact hD (fun z hz => hKD z.1 hz.1 z.2 hz.2)
  have hVD : ∀ p ∈ V, ∀ q ∈ tsupport χ, (p, q) ∈ D :=
    fun p hp q hq => hVV' ⟨hp, hχV' hq⟩
  have hpow : ∀ n : ℕ, n ≠ 0 → ∀ j : ℕ,
      ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin m]→L[ℝ] ℝ)) × M =>
          (⟨z.2, χ z.2 ^ n • C z.1.1 z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
              (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)))
        ((V ×ˢ (univ : Set (E [⋀^Fin m]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun n hn j => contMDiffOn_cutoff_smul_jointDeg hD (fun p a q => C p a j q) (hC j)
      (hχ.pow n) (fun p hp q hq => hVD p hp q (tsupport_pow_subsetDeg χ hn hq))
  obtain ⟨α, hα⟩ := exists_forms_of_contMDiff_slicesDeg (I := I) (V := V)
    (fun p a j q => χ q • C p a j q)
    (fun p hp a j => contMDiff_slice_of_joint (fun p a q => χ q • C p a j q)
      (contMDiffOn_cutoff_smul_jointDeg hD (fun p a q => C p a j q) (hC j) hχ hVD) hp a)
  obtain ⟨β, hβ⟩ := exists_forms_of_contMDiff_slicesDeg (I := I) (V := V)
    (fun p a j q => χ q ^ 2 • C p a j q)
    (fun p hp a j => contMDiff_slice_of_joint (fun p a q => χ q ^ 2 • C p a j q)
      (hpow 2 two_ne_zero j) hp a)
  exact ⟨V, hV, hKV, hVD, fun r j => hpow (r + 1) (Nat.succ_ne_zero r) j, α, β, hα, hβ⟩

end JointCutoffCoefficientFormsDeg

section JointGaussianColumnResidualDeg
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology


variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (m : ℕ) : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- **Pointwise residual of a cut-off Gaussian column.** Let `χ` be locally one
at `q` and let the energy `e` agree near `q` with an energy `e₀` which is `C²`
at `q`; let the coefficients `b k`, `k ≤ N`, be `C²` at `q`. If the uncut
Gaussian polynomial with energy `e₀` and coefficients `b k` has exactly its
last source as heat residual at `(s, q)`, then the raw residual (explicit time
derivative minus heat generator) of the cut-off polynomial with energy `e` and
coefficients `χ² • b k` is its last source at `(s, q)`. -/
theorem gaussianColumn_cutoff_rawResidual_of_eventuallyEqDeg
    (g : SmoothRiemannianMetric I M)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)) (d : ℝ) (N : ℕ) {χ e e₀ : M → ℝ}
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {q : M}
    (hχ : χ =ᶠ[𝓝 q] 1) (he : ∀ᶠ y in 𝓝 q, e y = e₀ y)
    (he₀ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e₀ q)
    (hb : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, b k y⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin m]→L[ℝ] ℝ))) q)
    {s : ℝ} (hs : 0 < s)
    (hres : deriv (fun r => bundleGaussianPolynomial d e₀ b N r q) s -
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (bundleGaussianPolynomial d e₀ b N s) q -
          K q (bundleGaussianPolynomial d e₀ b N s q)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e₀ q / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (b N) q -
            K q (b N q))) :
    ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • b k q)) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • b k q)) -
      (rawBundleConnLap g ((LeviCivita g).alternating m)
          (bundleGaussianPolynomial d e (fun j y => χ y ^ 2 • b j y) N s) q -
        K q
          (bundleGaussianPolynomial d e (fun j y => χ y ^ 2 • b j y) N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating m) (fun y => χ y ^ 2 • b N y) q -
          K q (χ q ^ 2 • b N q)) := by
  have hA : ∀ k ≤ N, ∀ᶠ y in 𝓝 q, χ y ^ 2 • b k y = b k y := fun k _ =>
    hχ.mono fun y hy => by
      rw [hy, Pi.one_apply, one_pow, one_smul]
  have h := bundleGaussianPolynomial_residual_of_eventuallyEq g ((LeviCivita g).alternating m)
    (fun y => K y) d
    (a := fun j y => χ y ^ 2 • b j y) (a' := b) N he hA he₀ hb hres
  have hderiv :=
    (hasDerivAt_bundleGaussianPolynomial d e (fun j y => χ y ^ 2 • b j y) N q hs).deriv
  rw [hderiv] at h
  exact h

section Joint
variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev jointResidualTangentContinuityDeg :=
  IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)
variable [jointResidualTangentContinuityDeg (I := I) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Exact residual of the cut-off joint Gaussian column near the diagonal.**
Let `B` be a diagonal inverse branch of the exponential map, `D ⊆ B.dom` a set
of pairs and `C p a j` an arbitrary family of degree-`m` coefficient sections,
smooth at `q` for `(p, q) ∈ D`, whose uncut Gaussian polynomial with the branch
energy of `B.fixed p` has exactly its last source as heat residual at every
`(p, q) ∈ D`. Let `W` be a set of pairs contained in `D` such that at every
`(p, q) ∈ W` the cutoff `χ` is locally one near `q` and the global energy
`e p` locally agrees with the branch energy of `B.fixed p` near `q`. Then for
every `(p, q) ∈ W`, every input `a` and every `s > 0` the raw residual of the
cut-off column `bundleGaussianPolynomial d (e p) (χ² • C p a ·) N s` at `q` is
its last source. -/
theorem jointGaussianColumn_cutoff_rawResidualDeg
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) {D W : Set (M × M)} (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin m]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ))
    (d : ℝ) (N : ℕ)
    (hC : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ), ∀ j ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ))) z.2)
    (hres : ∀ z ∈ D, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial d (branchEnergy g (B.fixed z.1))
          (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (bundleGaussianPolynomial d (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          K z.2
            (bundleGaussianPolynomial d (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-d / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (C z.1 a N) z.2 -
            K z.2 (C z.1 a N z.2)))
    {χ : M → ℝ} {e : M → M → ℝ}
    (hW : ∀ z ∈ W, z ∈ D ∧ χ =ᶠ[𝓝 z.2] 1 ∧
      ∀ᶠ y in 𝓝 z.2, e z.1 y = branchEnergy g (B.fixed z.1) y) :
    ∀ z ∈ W, ∀ (a : E [⋀^Fin m]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) •
          ((e z.1 z.2 / (2 * s ^ 2) - d / (2 * s)) •
              (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
            ∑ k ∈ Finset.range (N + 1),
              ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
        (rawBundleConnLap g ((LeviCivita g).alternating m)
            (bundleGaussianPolynomial d (e z.1) (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
          K z.2
            (bundleGaussianPolynomial d (e z.1) (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m)
              (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
            K z.2 (χ z.2 ^ 2 • C z.1 a N z.2)) := by
  intro z hz a s hs
  obtain ⟨hzD, hχ, he⟩ := hW z hz
  have hdom : z.2 ∈ (B.fixed z.1).dom := (B.fixed_target z.2).mpr (hDB hzD)
  have he₀ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g (B.fixed z.1)) z.2 :=
    ((contMDiffOn_branchEnergy (B.fixed z.1) z.2 hdom).contMDiffAt
      ((B.fixed z.1).hom.open_target.mem_nhds hdom)).of_le (by simp)
  exact gaussianColumn_cutoff_rawResidual_of_eventuallyEqDeg g K d N hχ he he₀
    (fun k hk => (hC z hzD a k hk).of_le (by simp)) hs (hres z hzD a s hs)

end Joint

end JointGaussianColumnResidualDeg

end IndexTheory
