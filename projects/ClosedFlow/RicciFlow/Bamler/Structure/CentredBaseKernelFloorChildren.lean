/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingChildren

/-! # The base-change kernel floor, split into a distance child and a floor child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7131 (`SYNChangeBaseConv`); Bamler I (arXiv:2008.07093) Theorems 7.1–7.4, Proposition 9.5;
Bamler II (arXiv:2008.09298v2, compactness) Theorem 9.31 and the full-support property of
`𝔽`-limits.

The frozen `CentredBaseKernelFloorStatement` (`CentredLimitPastSplittingChildren.lean`) is closed
here by `centredBaseKernelFloor_of_children` over two generic children about one `LimitRow`
(a closed Ricci flow with a heat kernel on its whole time domain):

* `KernelPoleChangeDistanceStatement`: a kernel floor relative to `(p, T)` puts the point within a
  bounded `W₁`-type distance `∫ d_t(x, ·) dν_{p, T - 1/2; t}` of the conjugate measure of the
  earlier pole `(p, T - 1/2)`, given `r_Rm(p, T - 1/2) ≥ 1` and an entropy bound there;
* `KernelFloorOfDistanceStatement`: at a point of curvature radius `≥ r` and bounded `W₁`-type
  distance to `ν_{x₀, t₀; t}`, with bounded gap and entropy, the kernel `K(x₀, t₀; x, ·)` has a
  uniform positive floor on a short time window. This child carries the positivity of the
  base-changed kernel on every component of `ℛ_s` (paper line 7131); it is not taken from the
  target.

## Refute verdict for the parent (adversarial)

The parent is true. For any `Lc`, the chart points `xᵢ = Lc.chart i x` satisfy
`K(pᵢ, zᵢ + 1/2; xᵢ, tᵢ) ≥ c` and `r_Rm(xᵢ, tᵢ) ≥ r` at `tᵢ = zᵢ + 1/2 + s`, which is all the route
uses; no property of `Lc` relating it to the correspondence `C` is needed. Times: the kernel read
is the regular-slab kernel on `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]` at `tᵢ + σ`, inside the slab and before `zᵢ`
once `2 g ≤ δᵢ⁻¹` (`g = -(s + 1/2)`) and `η < g` (forced by the floor child, whose window lies in
its gap). Junk: both children measure distance with the extended distance in a lower integral,
so a point in another component (distance `⊤`) never satisfies the distance hypothesis; with
`(·).toReal` it would, and the floor would fail there. Static flat rows: both kernels are
Euclidean Gaussians and both children hold with explicit constants.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child 1: a kernel floor at the later pole bounds the distance to the earlier pole's
conjugate measure** (Bamler I Theorems 7.1–7.4 (kernel and Gaussian upper bounds about an
`H_n`-centre), Proposition 9.5, the variance bound, `W₁`-monotonicity, and the entropy
comparison at nearby points used for `CentredPoleForwardEntropyStatement`).

For every `Y, A, c > 0` and gap range `0 < τ₁ ≤ τ₂` there is `D` such that, for every limit row
`Z` (pole `(p, T)`), time `t` and point `x`: if the domain contains `[T - 1/2 - 2τ₂, T]`, the gap
`T - 1/2 - t` lies in `[τ₁, τ₂]`, `r_Rm(p, T - 1/2) ≥ 1`, `𝒩_{p, T - 1/2}(2τ₂) ≥ -A` and
`K(p, T; x, t) ≥ c`, then `∫ d_t(x, y) dν_{p, T - 1/2; t}(y) ≤ D`.

*Why true.* By reproduction `K(p, T; x, t) = ∫ K(p, T; y, T - 1/2) K(y, T - 1/2; x, t) dy`. The
two-sided bound `|Rm| ≤ 1` on `P(p, T - 1/2; 1)` (clipped at `T`) gives
`d_{W₁}(δ_p, ν_{p, T; T - 1/2}) ≤ C` (local concentration plus the variance bound
`Var ≤ H_n/2`). For `y` near `p`, `𝒩_{y, T - 1/2} ≥ -A - C` (entropy comparison), so the
Gaussian bound gives `K(y, T - 1/2; x, t) ≤ C exp(-d_t(z_y, x)² / (C τ₂))` about an
`H_n`-centre `z_y`, and the centres `z_y`, `z_p` are `C`-close by
`W₁`-monotonicity; far `y` carry Gaussian-small weight. So `c ≤ K(p, T; x, t)`
forces `d_t(x, z_p) ≤ D'`, and then `∫ d_t(x, ·) dν_{p, T - 1/2; t} ≤ D' + √(H_n τ₂)`.
Size: about 300–400 lines over Gaussian/variance producers (none is yet named at row level).

*Refute notes.* The gap is bounded below by `τ₁ > 0`, so `t < T - 1/2` and the kernel is read
before both poles. Distance is the extended distance in a lower integral (no `toReal` escape).
Static flat `ℝ⁴`: `c ≤ (4π(T - t))⁻² e^{-|x-p|²/4(T-t)}` gives `|x - p|² ≤ C` and the integral is
`≤ |x - p| + C`. -/
def KernelPoleChangeDistanceStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (Y A c τ₁ τ₂ : ℝ), 0 < c → 0 < τ₁ → τ₁ ≤ τ₂ → ∃ D : ℝ,
    ∀ (Z : LimitRow.{u} E Y) (t : ℝ) (x : Z.M),
      Icc (Z.T - 1 / 2 - 2 * τ₂) Z.T ⊆ Z.D.carrier →
      Z.T - 1 / 2 - t ∈ Icc τ₁ τ₂ →
      ENNReal.ofReal 1 ≤ curvatureRadius Z.S Z.p (Z.T - 1 / 2) →
      -A ≤ pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 / 2 - 2 * τ₂) (Z.T - 1 / 2) Z.p →
      c ≤ Z.K Z.p Z.T x t →
      ∫⁻ y, riemannianEDistOf (Z.S.base.metric t) x y
          ∂conjugateKernelMeasure Z.S.base.metric Z.K (Z.T - 1 / 2) Z.p t ≤
        ENNReal.ofReal D

variable (E) in
/-- **Child 2: the kernel floor at bounded distance and curvature radius** (Bamler II, change of
base point `SYNChangeBaseConv` / Theorem 9.31 and full support of `𝔽`-limits; Bamler I
Theorems 7.1–7.2 and Proposition 9.5 for the uniform estimates).

For every `Y, A, D`, `r > 0` and gap range `0 < τ₁ ≤ τ₂` there are `η, κ > 0` such that, for
every limit row `Z`, base point `(x₀, t₀)` and `(x, t)`: if the domain contains
`[t₀ - 2τ₂, t₀]`, `t₀ - t ∈ [τ₁, τ₂]`, `𝒩_{x₀, t₀}(2τ₂) ≥ -A`, `r_Rm(x, t) ≥ r` and
`∫ d_t(x, y) dν_{x₀, t₀; t}(y) ≤ D`, then `K(x₀, t₀; x, t + σ) ≥ κ` for all `σ ∈ [-η, η]`.

*Why true.* Contradiction and compactness: along a sequence of counterexamples pass to an
`𝔽`-limit of `(Zᵢ, ν_{x₀ᵢ, t₀ᵢ; ·})` (Bamler II compactness, entropy bound); the limit is an
`H_n`-concentrated metric flow with full support. The points `(xᵢ, tᵢ)` have bounded `W₁`-distance
to `ν_{x₀ᵢ, t₀ᵢ; tᵢ}`, hence converge within the correspondence to some `x∞`, regular since
`r_Rm ≥ r` (lower semicontinuity of `r_Rm` in the limit), and the convergence is
smooth near `x∞` together with the kernels (Theorem 9.31). The limit density `K∞` is a
nonnegative conjugate heat solution on `ℛ`; if it vanished at a point of `ℛ_{t'}` near `x∞`, the
strong maximum principle would make it vanish on an open set of `ℛ_{t''}`, `t'' > t'`, which
has positive `ν_{x₀∞; t''}`-measure by full support. So `K∞ > 0` near `(x∞, t∞)`, contradicting
`K(x₀ᵢ, t₀ᵢ; xᵢ, tᵢ + σᵢ) → 0`. This is the positivity of the base-changed kernel on every
component of `ℛ_s` (paper line 7131), stated quantitatively and for rows. Size: beyond 400.
Suggested further split (reproduction / Chapman–Kolmogorov): `K(x₀, t₀; x, t') ≥
∫_B K(x₀, t₀; y, t' + ε) K(y, t' + ε; x, t') dy` with (i) a short-gap local floor
`K(y, t' + ε; x, t') ≥ c(n, r)` for `y ∈ B(x, ρ)`, in the form of Lane C's
`kernel_chart_lower_of_rowGen` (chart on `B(0, ρ)`, `scal ≤ Λ`, `χ^* g ≤ 2 eucl`,
`σ ∈ [-1/8, -η]`), and (ii) a ball-mass floor `ν_{x₀, t₀; t' + ε}(B(x, ρ)) ≥ m`, which keeps the
full-support content.

*Refute notes.* The window `t + σ` stays in `[t₀ - 2τ₂, t₀)` once `η < τ₁`, `η ≤ τ₂`, so no
time outside the kernel's domain or after the pole is read. Extended distance in a lower
integral: a point in a component without mass has distance `⊤` and is excluded. The radius is
that of `Z.S` on its own domain, which contains the parabolic window clipped at height
`min(r, √τ₁)`. Static flat `ℝ⁴`: explicit Gaussian floor. -/
def KernelFloorOfDistanceStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (Y A D r τ₁ τ₂ : ℝ), 0 < r → 0 < τ₁ → τ₁ ≤ τ₂ → ∃ η : ℝ, 0 < η ∧ ∃ κ : ℝ, 0 < κ ∧
    ∀ (Z : LimitRow.{u} E Y) (x₀ : Z.M) (t₀ : ℝ) (x : Z.M) (t : ℝ),
      Icc (t₀ - 2 * τ₂) t₀ ⊆ Z.D.carrier →
      t₀ - t ∈ Icc τ₁ τ₂ →
      -A ≤ pointedNashEntropy Z.S.base.metric Z.K (t₀ - 2 * τ₂) t₀ x₀ →
      ENNReal.ofReal r ≤ curvatureRadius Z.S x t →
      ∫⁻ y, riemannianEDistOf (Z.S.base.metric t) x y
          ∂conjugateKernelMeasure Z.S.base.metric Z.K t₀ x₀ t ≤ ENNReal.ofReal D →
      ∀ σ ∈ Icc (-η) η, κ ≤ Z.K x₀ t₀ x (t + σ)

/-! ## Row facts -/

private theorem splittingStart_one (T ε : ℝ) : splittingStart T ε 1 = T - ε⁻¹ := by
  simp only [splittingStart, one_pow, mul_one]

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

variable [NeZero (Module.finrank ℝ E)]

/-- **`𝒩_{pᵢ,zᵢ}(τ) ≥ -A` for the regular-slab kernel at every scale `τ ≤ δᵢ⁻¹`**
(as `splitRow_entropy`, at scale `τ`). -/
theorem entropy_scale (h : CentredPastRows A X e y w T₀ L z p B δ D) (i : ℕ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ : τ ≤ (δ i)⁻¹) :
    -A ≤ pointedNashEntropy (X i).data.S.base.metric (h.poleSource i).kernel
      ((z i).time - τ) (z i).time (p i) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hJ := h.slab i
  have h100 := h.start_add i
  have hst := splittingStart_one (z i).time (δ i)
  have hK : IsEvolvingHeatKernel (X i).data.S.family.metric (splittingStart (z i).time (δ i) 1)
      ((z i).time + 1 / 2) (h.poleSource i).kernel := (h.poleSource i).isKernel
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆
      (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1 / 2) ⊆
      (X i).domain.carrier := hJ.trans (X i).domain.regular_subset
  have hN : -A ≤ pointedNashEntropy (X i).data.S.base.metric (h.poleSource i).kernel
      (splittingStart (z i).time (δ i) 1) (z i).time (p i) := by
    rw [pointedNashEntropy_eq_of_kernel_row_eq (X i).data.S.base.metric
      (fun q => h.poleSource_kernel_eq i le_rfl (by linarith) q)]
    exact h.entropy i
  have hm := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    (by linarith : (z i).time ≤ (z i).time + 1 / 2)
    (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩) hn (p i)
  have hmono := hm
    (show τ ∈ Ioc 0 ((z i).time - splittingStart (z i).time (δ i) 1) from
      ⟨hτ0, by rw [hst]; linarith⟩)
    (show (z i).time - splittingStart (z i).time (δ i) 1 ∈
      Ioc 0 ((z i).time - splittingStart (z i).time (δ i) 1) from ⟨by linarith, le_rfl⟩)
    (by rw [hst]; linarith)
  simp only [sub_sub_cancel] at hmono
  exact hN.trans hmono

end CentredPastRows

/-- The curvature radius is antitone in the time domain (fewer times are tested). -/
private theorem curvatureRadius_le_of_carrier_subset' {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {D D' : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (S' : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D')
    (hb : S.base = S'.base) (hD : D'.carrier ⊆ D.carrier) (x : M) (t : ℝ) :
    curvatureRadius S x t ≤ curvatureRadius S' x t := by
  unfold curvatureRadius parabolicBoundRadius
  rw [hb]
  refine iSup₂_le fun r hr => le_iSup₂_of_le (f := fun r (_ : IsParabolicBoundRadius _ _ _ _ _ r)
    => ENNReal.ofReal r) r ⟨hr.1, fun s hs => hr.2 s (hD hs)⟩ le_rfl

/-! ## The closure -/

/-- **`CentredBaseKernelFloorStatement` over the distance child and the floor child.** -/
theorem centredBaseKernelFloor_of_children
    (h1 : KernelPoleChangeDistanceStatement.{u} E)
    (h2 : KernelFloorOfDistanceStatement.{u} E) :
    CentredBaseKernelFloorStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim c s hs hs' Lc K hK
  set g : ℝ := -(s + 1 / 2) with hg
  have hg0 : 0 < g := by linarith
  obtain ⟨η₀, hη₀, c₀, hc₀, hden⟩ := Lc.density_lower K hK
  obtain ⟨r, hr, hrad⟩ := Lc.radius_lower K hK
  obtain ⟨D₁, hD₁⟩ := h1 hdim Y A c₀ g g hc₀ hg0 le_rfl
  obtain ⟨η, hη, κ, hκ, hfl⟩ := h2 hdim Y A D₁ r g g hr hg0 le_rfl
  refine ⟨η, hη, κ, hκ, ?_⟩
  have hφ : Tendsto φ atTop atTop := hlim.1.tendsto_atTop
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto, Eventually.of_forall h.pos⟩
  have hδ : ∀ᶠ i in atTop, 2 * g ≤ (δ (φ i))⁻¹ :=
    (hpos.inv_tendsto_nhdsGT_zero.comp hφ).eventually (eventually_ge_atTop (2 * g))
  filter_upwards [hden, hrad, hδ] with i hi hri hδi σ hσ x hx
  set Z := h.limitRow Y hent (φ i)
  have hst := splittingStart_one (z (φ i)).time (δ (φ i))
  have hT : Z.T = (z (φ i)).time + 1 / 2 := rfl
  have ht0 : Z.T - 1 / 2 = (z (φ i)).time := by rw [hT]; ring
  have hcarZ : Z.D.carrier =
      Icc (splittingStart (z (φ i)).time (δ (φ i)) 1) ((z (φ i)).time + 1 / 2) := rfl
  have hcar : Icc ((z (φ i)).time - 2 * g) (z (φ i)).time ⊆ Z.D.carrier := by
    rw [hcarZ, hst]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hcar1 : Icc (Z.T - 1 / 2 - 2 * g) Z.T ⊆ Z.D.carrier := by
    rw [hcarZ, hst, hT]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hent' : -A ≤ pointedNashEntropy Z.S.base.metric Z.K ((z (φ i)).time - 2 * g)
      (z (φ i)).time Z.p :=
    h.entropy_scale (φ i) (by linarith) hδi
  have hrad0 : ENNReal.ofReal 1 ≤ curvatureRadius Z.S Z.p (z (φ i)).time :=
    (h.radius (φ i)).trans (curvatureRadius_le_of_carrier_subset' (X (φ i)).data.S Z.S rfl
      ((h.slab (φ i)).trans (X (φ i)).domain.regular_subset) _ _)
  have hgap : (z (φ i)).time - (Z.T + s) ∈ Icc g g := by
    rw [hT]
    constructor <;> linarith
  have hd := hD₁ Z (Z.T + s) (Lc.chart i x) hcar1 (by rw [ht0]; exact hgap)
    (by rw [ht0]; exact hrad0) (by rw [ht0]; exact hent')
    (by have h0 := hi 0 ⟨by linarith, by linarith⟩ x hx; rwa [add_zero] at h0)
  rw [ht0] at hd
  have hfloor := hfl Z Z.p (z (φ i)).time (Lc.chart i x) (Z.T + s) hcar hgap hent' (hri x hx)
    hd σ hσ
  have heq : (z (φ i)).time + (s + 1 / 2) + σ = Z.T + s + σ := by rw [hT]; ring
  rw [heq]
  exact hfloor

end RicciFlow.Bamler.Structure
