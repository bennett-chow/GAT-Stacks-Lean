/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ChartSliceBracketProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # (c12) `C²` chart convergence gives convergence of the Perelman bracket, split

`PerelmanBracketChartC2TendstoStatement` (`Thm1569ChartSliceBracketProof.lean:80`, frozen,
generic Riemannian geometry) is closed here (`perelmanBracketChartC2Tendsto_of_children`) over
three named children, through the explicit jet formula `bracketJet`
(`τ (2 g^{ij}(∂ᵢ∂ⱼf - Γᵏᵢⱼ ∂ₖf) - g^{ij}∂ᵢf ∂ⱼf + R(J)) + f`, `R(J) = scalarJet`):

* (c1) `PerelmanBracketJetNaturalityStatement`: for `φ : ℝ^d → M` smooth with injective
  differential on an open `U ∋ y₀`, `dim M = d`, the bracket of `(g, f)` at `φ y₀` equals
  `bracketJet` of the `2`-jets at `y₀` of the pulled back coefficients and of `f ∘ φ`, minus `n`;
* (c0) `PerelmanBracketChartLocalImmersionStatement`: `c'⁻¹` and eventually `ψₖ ∘ c'⁻¹` are
  smooth with injective differential on one open neighbourhood of `c' p`;
* (c2) `PerelmanBracketChartJetTendstoStatement`: the `2`-jets at `c' p` of the pulled back
  coefficients and of `fₖ ∘ ψₖ ∘ c'⁻¹` converge to those of `g` and `f ∘ c'⁻¹`.

The continuity of `bracketJet` at a jet with invertible value (`bracketJet_continuousAt`) is
proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE

namespace RicciFlow.Bamler.Structure

/-! ## The jet formula -/

/-- A scalar `2`-jet: value, first and second derivative. -/
abbrev ScalarJet2 (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  ℝ × (V →L[ℝ] ℝ) × (V →L[ℝ] V →L[ℝ] ℝ)

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Perelman bracket without the dimension, `τ(2Δf - |∇f|² + R) + f`, as a function of a
metric `2`-jet `J` and a scalar `2`-jet `F` in the basis `chartModelBasis V`:
`Δf = g^{ij}(∂ᵢ∂ⱼf - Γᵏᵢⱼ ∂ₖf)`, `|∇f|² = g^{ij}∂ᵢf ∂ⱼf`, `R = scalarJet`. -/
def bracketJet (τ : ℝ) (J : MatJet V (Module.finrank ℝ V)) (F : ScalarJet2 V) : ℝ :=
  τ * (2 * (∑ i, ∑ j, (Matrix.of J.1)⁻¹ i j *
        (F.2.2 (chartModelBasis V i) (chartModelBasis V j) -
          ∑ k, DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V) J i j k *
            F.2.1 (chartModelBasis V k))) -
      ∑ i, ∑ j, (Matrix.of J.1)⁻¹ i j * F.2.1 (chartModelBasis V i) *
        F.2.1 (chartModelBasis V j) +
      ChartScalar.scalarJet V J) + F.1

variable {V}

/-- `bracketJet` is continuous at every jet whose value is an invertible matrix. -/
theorem bracketJet_continuousAt (τ : ℝ) {J : MatJet V (Module.finrank ℝ V)} (F : ScalarJet2 V)
    (hJ : (Matrix.of J.1).det ≠ 0) :
    ContinuousAt (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V =>
      bracketJet V τ q.1 q.2) (J, F) := by
  have hinv : ∀ i j, ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => (Matrix.of q.1.1)⁻¹ i j) (J, F) :=
    fun i j => ContinuousAt.comp (g := fun p : MatJet V (Module.finrank ℝ V) =>
      (Matrix.of p.1)⁻¹ i j) (contDiffAt_jetInvGram hJ i j).continuousAt continuousAt_fst
  have hchr : ∀ i j k, ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V =>
        DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V) q.1 i j k) (J, F) :=
    fun i j k => ContinuousAt.comp (g := fun p : MatJet V (Module.finrank ℝ V) =>
      DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V) p i j k)
      (DifferentialGeometry.Analysis.contDiffAt_jetChristoffel _ hJ i j k).continuousAt
      continuousAt_fst
  have hR : ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => ChartScalar.scalarJet V q.1)
      (J, F) :=
    ContinuousAt.comp (g := fun p : MatJet V (Module.finrank ℝ V) => ChartScalar.scalarJet V p)
      (ChartScalar.contDiffAt_scalarJet hJ).continuousAt continuousAt_fst
  have h1 : ∀ v : V, Continuous
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => q.2.2.1 v) := fun v =>
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).clm_apply continuous_const
  have h2 : ∀ v w : V, Continuous
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => q.2.2.2 v w) := fun v w =>
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).clm_apply
      continuous_const).clm_apply continuous_const
  have h0 : Continuous (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => q.2.1) :=
    continuous_fst.comp continuous_snd
  unfold bracketJet
  refine ((continuousAt_const.mul ((continuousAt_const.mul ?_).sub ?_ |>.add hR)).add
    h0.continuousAt)
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hinv i j).mul ((h2 _ _).continuousAt.sub (tendsto_finsetSum _ fun k _ =>
        (hchr i j k).mul (h1 _).continuousAt))
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hinv i j).mul (h1 _).continuousAt).mul (h1 _).continuousAt

/-! ## Children -/

/-- **(c1) Naturality of the Perelman bracket in a local parametrization** (generic).
Let `M` be a manifold modelled on `E`, `dim E = d`, with a metric `g` and a function `f` smooth at
`φ y₀`, and let `φ : ℝ^d → M` be smooth with injective differential on an open `U ∋ y₀`. Then the
bracket `τ(2Δf - |∇f|² + R) + f - n` at `φ y₀` is `bracketJet` of the `2`-jet at `y₀` of the
coefficients `z ↦ (g(dφ eᵢ, dφ eⱼ))ᵢⱼ` and of the `2`-jet of `f ∘ φ`, minus `n = dim E`.

*Why true.* `φ|U` is a local diffeomorphism (`isLocalDiffeomorph_of_injective_mfderiv`), an
isometry `(U, φ^* g) → (M, g)`; `R`, `Δ = div ∇` and `|∇·|²` are natural
(`metricScalarAt_localPull` for `R`), and in the identity chart of `U` the coefficients are
`g_{ij}`, so `R` is `scalarJet` (`metricScalarAt_eq_scalarJet`, proved), `|∇f|² = g^{ij}∂ᵢf∂ⱼf`
and `Δf = g^{ij}(∂ᵢ∂ⱼf - Γᵏᵢⱼ∂ₖf)` with `Γ = jetChristoffel` (`f` is `C²` near `φ y₀` since it is
`C^∞` at `φ y₀`).
*Model:* `φ = id`, `M = ℝ^d` Euclidean: `R = 0`, `Γ = 0`, `Δ = ∑ ∂ᵢ²` on both sides.
*Size:* 120–200 lines; next split: (c1a) chart Laplacian formula at the chart centre (after
`metricScalarAt_eq_scalarJet_chart`), (c1b) gradient-norm chart formula, (c1c) naturality of `Δ`
and `|∇·|²` under `localPullMetric`. -/
def PerelmanBracketJetNaturalityStatement.{v, w} : Prop :=
  ∀ {d : ℕ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ) (τ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → IsOpen U → y₀ ∈ U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y)) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (φ y₀) →
    perelmanDifferentialBracket g τ f (φ y₀) =
      bracketJet (EuclideanSpace ℝ (Fin d)) τ
        (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀)
        (jet2 (f ∘ φ) y₀) - (Module.finrank ℝ E : ℝ)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(c0) One open neighbourhood of `c' p` on which `c'⁻¹` and eventually `ψₖ ∘ c'⁻¹` are
immersions.** In the setting of (c12): `c'⁻¹` is smooth with injective differential near `c' p`;
eventually `ψₖ ∘ c'⁻¹` is smooth with injective differential on the same neighbourhood.

*Why true.* `c'⁻¹` is smooth on `c'.target` (`c'` in the maximal atlas) with invertible
differential. `U' := interior K ∩ c'.target ∩ c'⁻¹ ⁻¹' U` is open and contains `c' p`; eventually
`ψₖ ∘ c'⁻¹` is smooth on it. The limit coefficients `g(dc'⁻¹ v, dc'⁻¹ v)` are continuous and
positive on the compact `K × {|v| = 1}`, hence `≥ λ > 0`; the `C⁰` part of the convergence gives
`gₖ(d(ψₖ ∘ c'⁻¹) v, d(ψₖ ∘ c'⁻¹) v) ≥ λ/2 > 0` there for large `k`, so the differential kills no
unit vector.
*Model:* `ψₖ = id + εₖ A` on `ℝ^d`.
*Size:* 60–90 lines. -/
def PerelmanBracketChartLocalImmersionStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)] [∀ k, T2Space (M k)]
    (g : SmoothRiemannianMetric (𝓡 d) N) (gk : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (M k))
    (ψ : ∀ k, N → M k) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (U : Set N) (p : N),
    d = Module.finrank ℝ E →
    c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N → p ∈ c'.source →
    IsCompact K → K ⊆ c'.target → K ∈ 𝓝 (c' p) →
    IsOpen U → p ∈ U → (∀ᶠ k in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U) →
    MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 2
      (fun k => rowSliceMetricCoord (gk k) (ψ k) c') (sliceMetricCoord g c') →
    ∃ U' : Set (EuclideanSpace ℝ (Fin d)), IsOpen U' ∧ c' p ∈ U' ∧
      ContMDiffOn (𝓡 d) (𝓡 d) ∞ c'.symm U' ∧
      (∀ y ∈ U', Function.Injective (mfderiv (𝓡 d) (𝓡 d) c'.symm y)) ∧
      ∀ᶠ k in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k ∘ c'.symm) U' ∧
        ∀ y ∈ U', Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) (ψ k ∘ c'.symm) y)

variable (E) in
/-- **(c2) Convergence of the coordinate `2`-jets at `c' p`.** In the setting of (c12), the
`2`-jets at `c' p` of `z ↦ (gₖ(d(ψₖ ∘ c'⁻¹) eᵢ, d(ψₖ ∘ c'⁻¹) eⱼ))ᵢⱼ` and of `fₖ ∘ ψₖ ∘ c'⁻¹`
converge to those of `z ↦ (g(dc'⁻¹ eᵢ, dc'⁻¹ eⱼ))ᵢⱼ` and of `f ∘ c'⁻¹`.

*Why true.* Entry `(i, j)` of the coefficient field is `rowSliceMetricCoord (gk k) (ψ k) c'` on the
affine slice `z ↦ (z, eᵢ, eⱼ)`, up to the factor `|eᵢ||eⱼ|` (bilinearity in `(v, w)`), with
`(z, eᵢ/|eᵢ|, eⱼ/|eⱼ|) ∈ K × B × B` for `z ∈ K`; `mapCPConvergenceOn_affine_slice` and
`mapCPConvergenceOn_pi` give entrywise and then matrix `C²` convergence on `K`. Both sides are
`C²` near `c' p` (eventually; `ψₖ` smooth on `U`, `fₖ` is `C^∞` at `ψₖ p`, `f` at `p`), so the
`C²` bound of the difference at `c' p` gives convergence of `(value, fderiv, fderiv ∘ fderiv)`
(`norm_iteratedFDeriv_fderiv`, `iteratedFDeriv_one_apply`).
*Model:* `ψₖ = id + εₖ A`, `fₖ = f`.
*Size:* 90–140 lines; next split: (c2a) scalar `C²` convergence at an interior point gives `jet2`
convergence (40–60); (c2b) entrywise slice and matrix assembly (50–80). -/
def PerelmanBracketChartJetTendstoStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)] [∀ k, T2Space (M k)]
    (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ)
    (gk : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (M k)) (fk : ∀ k, M k → ℝ)
    (ψ : ∀ k, N → M k) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (U : Set N) (p : N),
    d = Module.finrank ℝ E →
    c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N → p ∈ c'.source →
    IsCompact K → K ⊆ c'.target → K ∈ 𝓝 (c' p) →
    IsOpen U → p ∈ U → (∀ᶠ k in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U) →
    ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ f p →
    (∀ᶠ k in atTop, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fk k) (ψ k p)) →
    MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 2
      (fun k => rowSliceMetricCoord (gk k) (ψ k) c') (sliceMetricCoord g c') →
    MapCPConvergenceOn K 2 (fun k z => fk k (ψ k (c'.symm z))) (fun z => f (c'.symm z)) →
    Tendsto (fun k =>
      (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients (gk k) (ψ k ∘ c'.symm)))
          (c' p), jet2 (fk k ∘ ψ k ∘ c'.symm) (c' p))) atTop
      (𝓝 (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g c'.symm)) (c' p),
        jet2 (f ∘ c'.symm) (c' p)))

/-! ## The glue -/

/-- **(c12) `PerelmanBracketChartC2TendstoStatement`** over (c0), (c1) (at the two universe
levels of `N` and of the rows) and (c2). -/
theorem perelmanBracketChartC2Tendsto_of_children
    (hc0 : PerelmanBracketChartLocalImmersionStatement.{u} E)
    (hc1N : PerelmanBracketJetNaturalityStatement.{u, 0})
    (hc1M : PerelmanBracketJetNaturalityStatement.{u, uE})
    (hc2 : PerelmanBracketChartJetTendstoStatement.{u} E) :
    PerelmanBracketChartC2TendstoStatement.{u} E := by
  intro d N _ _ _ _ M _ _ _ _ g f gk fk ψ τ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hf hfk hg
    hfc
  obtain ⟨U', hU'o, hpU', hcs, hcinj, hev⟩ :=
    hc0 g gk ψ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hg
  have hJ := hc2 g f gk fk ψ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hf hfk hg hfc
  have hcp : c'.symm (c' p) = p := c'.left_inv hp
  have hlim := hc1N g f τ c'.symm U' (c' p) finrank_euclideanSpace_fin.symm hU'o hpU' hcs hcinj
    (by rw [hcp]; exact hf)
  rw [hcp] at hlim
  have hn : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  rw [hn] at hlim
  have hk : ∀ᶠ k in atTop,
      bracketJet (EuclideanSpace ℝ (Fin d)) τ
          (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients (gk k) (ψ k ∘ c'.symm)))
            (c' p)) (jet2 (fk k ∘ ψ k ∘ c'.symm) (c' p)) - (Module.finrank ℝ E : ℝ) =
        perelmanDifferentialBracket (gk k) τ (fk k) (ψ k p) := by
    filter_upwards [hev, hfk] with k hk hfk'
    have e : (ψ k ∘ c'.symm) (c' p) = ψ k p := by simp only [Function.comp_apply, hcp]
    have h := hc1M (gk k) (fk k) τ (ψ k ∘ c'.symm) U' (c' p) hd hU'o hpU' hk.1 hk.2
      (by rw [e]; exact hfk')
    rw [e] at h
    exact h.symm
  have hdet : (Matrix.of (jet2 (coefficientGram
      (Geometry.pullbackMetricCoefficients g c'.symm)) (c' p)).1).det ≠ 0 :=
    ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      Geometry.pullbackMetricCoefficients_pos g (hcinj _ hpU') hv
  rw [hlim]
  exact (((bracketJet_continuousAt τ _ hdet).tendsto.comp hJ).sub_const _).congr' hk

end RicciFlow.Bamler.Structure
