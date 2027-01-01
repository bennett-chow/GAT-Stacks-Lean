/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceAssembled
import RicciFlow.Bamler.Structure.Thm1569RowWEntropyProof
import RicciFlow.Geometry.Metric.TensorCoordinates

/-! # Theorem 15.69, first line of (15.70): the tensor child `hT`, split (J689)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (`eq_soliton_eq_limit_1`, l.5585), proof second
paragraph (l.5607–5614): in case (b) `𝒩_{xᵢ,0}(τ) → W` at every scale, hence `𝒲_{xᵢ,0} → W`
locally uniformly in the scale, so by Perelman's monotonicity (`eq_ddt_2_NN`, l.1864–1866)
`∫_a^b 2τ ∫ |Ric + ∇²fᵢ - g/2τ|² dνⁱ dτ = 𝒲ᵢ(a) - 𝒲ᵢ(b) → 0`, and this passes to the limit.

`Thm1569TensorStatement` (`Thm1569SelfSimilar.lean:309`, frozen) is closed here over CSR`(n, 3)`
(the binder `thm1569_four_coneALE` already has; it supplies the pole Nash convergence through
`thm1569PoleNashConvergence_of_csrThree`) and two open children. No new statement mentions
`hessTensorAt`; the defect is the orthonormal-frame supremum `thm1569FrameDefect` of
`Ric(e_j, e_k) + hessFun f (e_j, e_k) - c g(e_j, e_k)`.

* (T-1a) `Thm1569RowTensorBandStatement` (OPEN): on one row, the band defect
  `∫_a^b ∫ 2τ |Ric + ∇²f - g/2τ|² dν_{T-τ} dτ` is at most `𝒲(a) - 𝒲(b)`.
* (T-1) `Thm1569RowTensorL2Statement`: in case (b) the row band defects tend to `0` along `φ`.
  PROVED over CSR`(n, 3)` and (T-1a) (`thm1569RowTensorL2_of_csrThree`), with the proved (Sc-1a)
  `thm1569RowWEntropyOfNash`.
* (T-2) `Thm1569TensorLimitPassageStatement` (OPEN): vanishing row band defects give a vanishing
  frame defect of the limit potential in every regular chart.
* (T-3) `thm1569SolitonEq_of_frame`: PROVED bridge, frame defect `0` ⇒ `Thm1569SolitonEq`
  (`hessTensorAt` only inside the proof, through `normSq0S`).

Glue: `thm1569Tensor_of_csrThree_children` and, in the binder shape of `thm1569_four_coneALE`,
`thm1569Tensor_euclidean_of_csrThree_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The frame defect (no `hessTensorAt`) -/

section Frame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The squared soliton defect `|Ric + ∇²f - c g|²_g` at `p`**, as the supremum over
`g`-orthonormal frames of `∑_{j,k} (Ric + ∇²f - c g)(e_j, e_k)²`; `∇²f` is `hessFun`. Universe
polymorphic and model-general sibling of `frameSolitonDefect`. -/
def thm1569FrameDefect [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (c : ℝ) (p : M) : ℝ≥0∞ :=
  ⨆ (e : Fin (Module.finrank ℝ E') → TangentSpace I p)
    (_ : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0),
    ENNReal.ofReal (∑ j, ∑ k, (metricRicciAt g p (vec2 (e j) (e k)) +
      hessFun g f p (e j) (e k) - c * g.inner p (e j) (e k)) ^ 2)

omit [FiniteDimensional ℝ E'] in
/-- A `g`-orthonormal family at `p` is linearly independent. -/
theorem thm1569_orthonormalFrame_linearIndependent (g : SmoothRiemannianMetric I M) {p : M}
    {m : ℕ} {e : Fin m → TangentSpace I p}
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    LinearIndependent ℝ e := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have h := congrArg (fun v => g.inner p v (e i)) hc
  simpa [map_sum, he] using h

/-- Every tangent space carries a `g`-orthonormal frame of `dim E'` vectors. -/
theorem thm1569_exists_orthonormalFrame (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ e : Fin (Module.finrank ℝ E') → TangentSpace I p,
      ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0 := by
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E' := rfl
  let cd : InnerProductSpace.Core ℝ (TangentSpace I p) := g.toRiemannianMetric.toCore p
  have hc : ContinuousAt (fun v : TangentSpace I p => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I p |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let nag : NormedAddCommGroup (TangentSpace I p) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E')) ℝ (TangentSpace I p) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim)
  exact ⟨fun i => b i, fun i j => (orthonormal_iff_ite.mp b.orthonormal) i j⟩

/-- A `g`-orthonormal frame of `dim E'` vectors as a basis of `T_pM`. -/
def thm1569OrthonormalFrameBasis (g : SmoothRiemannianMetric I M) {p : M}
    (e : Fin (Module.finrank ℝ E') → TangentSpace I p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    Module.Basis (Fin (Module.finrank ℝ E')) ℝ (TangentSpace I p) :=
  Module.Basis.mk (thm1569_orthonormalFrame_linearIndependent g he)
    ((thm1569_orthonormalFrame_linearIndependent g he).span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin]; rfl)).ge

theorem thm1569OrthonormalFrameBasis_apply (g : SmoothRiemannianMetric I M) {p : M}
    (e : Fin (Module.finrank ℝ E') → TangentSpace I p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) (j : Fin _) :
    thm1569OrthonormalFrameBasis g e he j = e j := by
  simp [thm1569OrthonormalFrameBasis]

/-- A vanishing frame defect makes every frame entry vanish. -/
theorem thm1569_frameEntries_eq_zero [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {c : ℝ} {p : M}
    (h : thm1569FrameDefect g f c p = 0) (e : Fin (Module.finrank ℝ E') → TangentSpace I p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    ∑ j, ∑ k, (metricRicciAt g p (vec2 (e j) (e k)) +
      hessFun g f p (e j) (e k) - c * g.inner p (e j) (e k)) ^ 2 = 0 := by
  have hle : ENNReal.ofReal (∑ j, ∑ k, (metricRicciAt g p (vec2 (e j) (e k)) +
      hessFun g f p (e j) (e k) - c * g.inner p (e j) (e k)) ^ 2) ≤
      thm1569FrameDefect g f c p := by
    unfold thm1569FrameDefect
    exact le_iSup₂_of_le e he le_rfl
  rw [h] at hle
  refine le_antisymm (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hle)) ?_
  positivity

end Frame

/-! ## (T-3): the bridge to the frozen form -/

section Bridge

variable {I : Set ℝ}

/-- **(15.70), first line, `hessTensorAt`-free**: the frame defect of `Ric + ∇²f - g/(2τ)`,
`τ = 𝔱(x₀) - s`, vanishes in every regular chart at relatively open chart times `s < 𝔱(x₀)`. -/
def Thm1569SolitonFrame (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < x₀.time → ∀ p : c.Carrier,
    thm1569FrameDefect (c.metric s)
      (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩)))
      (1 / (2 * ((x₀.time : ℝ) - s))) p = 0

/-- **(T-3) PROVED.** A vanishing frame defect gives the frozen tensor identity: in an orthonormal
basis the tensor norm `normSq0S` of `Ric + ∇²f - c g` is the frame sum, which is `0`. -/
theorem thm1569SolitonEq_of_frame {F : MetricFlow.{u} I} {n : ℕ} {x₀ : F.SpaceTime}
    (h : Thm1569SolitonFrame F n x₀) : Thm1569SolitonEq F n x₀ := by
  intro c s hs hlt p
  obtain ⟨e, he⟩ := thm1569_exists_orthonormalFrame (c.metric s) p
  have hON : ∀ j k, (c.metric s).inner p (thm1569OrthonormalFrameBasis (c.metric s) e he j)
      (thm1569OrthonormalFrameBasis (c.metric s) e he k) = if j = k then 1 else 0 := by
    intro j k
    rw [thm1569OrthonormalFrameBasis_apply, thm1569OrthonormalFrameBasis_apply, he]
  have h0 := thm1569_frameEntries_eq_zero (c.metric s) (h c s hs hlt p) e he
  rw [← normSq0S_eq_zero_iff (c.metric s) p 2,
    normSq0S_two_eq_sum_sq_of_orthonormal (c.metric s)
      (thm1569OrthonormalFrameBasis (c.metric s) e he) hON]
  rw [← h0]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hv : (fun i : Fin 2 => if i = 0 then thm1569OrthonormalFrameBasis (c.metric s) e he j
      else thm1569OrthonormalFrameBasis (c.metric s) e he k) = vec2 (e j) (e k) := by
    funext i
    simp only [thm1569OrthonormalFrameBasis_apply, vec2]
  rw [hv]
  congr 1

end Bridge

/-! ## Row defects and children -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The row band defect** `∫_a^b ∫ 2τ |Ric + ∇²f - g/(2τ)|² dν_{p,T; T - τ} dτ` of a limit
row, `f = kernelPotential` the potential of the conjugate kernel at the pole. -/
def thm1569RowTensorDefect {Y : ℝ} (X : LimitRow.{u} E Y) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Icc a b, ∫⁻ x, ENNReal.ofReal (2 * τ) *
      thm1569FrameDefect (X.S.base.metric (X.T - τ))
        (kernelPotential X.S.base.metric X.K (X.T - τ) X.T X.p) (1 / (2 * τ)) x
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - τ)

variable (E) in
/-- **(T-1a) Perelman's monotonicity on one row, integrated over a scale band.** For `0 < a ≤ b`
with `[T - 2b, T]` a row time interval, the band defect is at most `𝒲(a) - 𝒲(b)`, where
`𝒲(τ) = 𝒲(g_{T-τ}, K(p, T; ·, T - τ), τ)`.
*Why true:* `u_τ = K(p, T; ·, T - τ)` is a positive smooth solution of the conjugate heat equation
on the closed row manifold for `τ ∈ (0, 2b]`, so Perelman's formula
`d/dτ 𝒲(τ) = -2τ ∫ |Ric + ∇²f - g/(2τ)|² u_τ dg` (proved as `rowPerelmanWDerivGeneric` for
`M : Type` and model `ℝⁿ`; here the model is `E`, `M : Type u`) integrates over `[a, b]` to an
equality; the frame supremum is the tensor norm (`frameSolitonDefect_eq_ofReal_normSq0S`
pattern) and `f = kernelPotential` is the Perelman potential of `u_τ`. *Size:* 120–200 lines
(universe/model port of `rowPerelmanWDerivGeneric` + FTC). -/
def Thm1569RowTensorBandStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (X : LimitRow.{u} E Y) (a b : ℝ), 0 < a → a ≤ b →
    Icc (X.T - 2 * b) X.T ⊆ X.D.carrier →
    thm1569RowTensorDefect X a b ≤ ENNReal.ofReal
      (densityWEntropy (X.S.base.metric (X.T - a)) a (fun x => X.K X.p X.T x (X.T - a)) -
        densityWEntropy (X.S.base.metric (X.T - b)) b (fun x => X.K X.p X.T x (X.T - b)))

variable (E) in
/-- **(T-1) Row band defects tend to `0` in case (b).** -/
def Thm1569RowTensorL2Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        ∀ a b : ℝ, 0 < a → a ≤ b →
          Tendsto (fun k => thm1569RowTensorDefect (Z (φ k)) a b) atTop (𝓝 0)

variable (E) in
/-- **(T-2) Passage of the tensor identity to the limit.** Source: proof of Theorem 15.69,
second paragraph, "Passing these properties to the limit" (l.5612–5613), with Bamler II
Thm 9.31 (smooth convergence on `ℛ`, space-time) and Thm 9.12(f) (`dν_{x₀;s} = K(x₀; ·) dg_s`).
If along `φ` the row band defects over every band `[a, b] ⊂ (0, ∞)` tend to `0`, the frame
defect of `Ric + ∇²f - g/(2τ)` vanishes in every regular chart at every relatively open chart
time `s < 0`, `f = thm1569Potential`.
*Why true.* As (Sc-2), but space-time: fix a chart `c`, `s₀ ∈ c.openTimes`, `s₀ < 0`; since
`I = (-∞, 0]` and `s₀ < 0`, a band `(s₀ - η, s₀ + η) ⊂ c.times ∩ (-∞, 0)`. `ℛ ⊆ ℛ*` and Thm 9.31
along `φ` give `C²` convergence of the pulled back metrics and potentials on compact subsets of
`Q × (s₀ - η, s₀ + η)`, so the pulled back frame defects (a continuous function of the 2-jets)
converge locally uniformly; Fatou and injectivity of the maps give
`∫_{s₀-η}^{s₀+η} ∫_Q 2τ · defect_∞ · K(x₀; ·) dg_s ds ≤ liminf_k (row band defect over
[-s₀ - η, -s₀ + η]) = 0`. The integrand is jointly continuous and `K(x₀; ·) > 0` on `ℛ`, so the
defect vanishes at `(·, s₀)`. *Size:* 300–450 lines (the space-time Fatou is J660's (Gb-2b)
pattern; (c12) chart `C²` jets and (Sc-i-w) weights are reusable). -/
def Thm1569TensorLimitPassageStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 →
        (∀ a b : ℝ, 0 < a → a ≤ b →
          Tendsto (fun k => thm1569RowTensorDefect (Z (φ k)) a b) atTop (𝓝 0)) →
        Thm1569SolitonFrame R.flow (Module.finrank ℝ E) x₀

/-! ## (T-1) over CSR`(n, 3)` and (T-1a) -/

variable (E) in
/-- **(T-1) PROVED over CSR`(n, 3)` and (T-1a).** The pole Nash convergence
(`thm1569PoleNashConvergence_of_csrThree`) and case (b) give `𝒩ₖ(τ) → W` at every scale; the
proved (Sc-1a) `thm1569RowWEntropyOfNash` gives `𝒲ₖ(τ) → W` at every scale; (T-1a) bounds the
band defect by `𝒲ₖ(a) - 𝒲ₖ(b) → 0`. -/
theorem thm1569RowTensorL2_of_csrThree
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3)
    (hband : Thm1569RowTensorBandStatement.{u} E) :
    Thm1569RowTensorL2Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB a b ha hab
  have hpole := thm1569PoleNashConvergence_of_csrThree E hcsr
  have htol : Tendsto (fun k => (Z (φ k)).tolerance) atTop (𝓝 0) :=
    hlim.comp hZ.1.tendsto_atTop
  have hN : ∀ τ : ℝ, 0 < τ → Tendsto (fun k => pointedNashEntropy (Z (φ k)).S.base.metric
      (Z (φ k)).K ((Z (φ k)).T - τ) (Z (φ k)).T (Z (φ k)).p) atTop (𝓝 W) := by
    intro τ hτ
    have h := hpole Y Z hlim φ R C hZ hW x₀ hx₀ τ hτ
    rwa [hB τ hτ] at h
  have hWent := thm1569RowWEntropyOfNash (E := E) Y (fun k => Z (φ k)) htol W hN
  have hconv : ∀ τ : ℝ, 0 < τ → Tendsto (fun k => densityWEntropy
      ((Z (φ k)).S.base.metric ((Z (φ k)).T - τ)) τ
      (fun x => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x ((Z (φ k)).T - τ))) atTop (𝓝 W) := by
    intro τ hτ
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hδ : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
    have hmem : τ ∈ Icc (min (ε / 2) (1 / 2) * τ) τ :=
      ⟨mul_le_of_le_one_left hτ.le (by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]), le_rfl⟩
    filter_upwards [hWent τ hτ (min (ε / 2) (1 / 2)) hδ] with k hk
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hk τ hmem) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  have hup : Tendsto (fun k => ENNReal.ofReal
      (densityWEntropy ((Z (φ k)).S.base.metric ((Z (φ k)).T - a)) a
          (fun x => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x ((Z (φ k)).T - a)) -
        densityWEntropy ((Z (φ k)).S.base.metric ((Z (φ k)).T - b)) b
          (fun x => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x ((Z (φ k)).T - b))))
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto (W - W)).comp
      ((hconv a ha).sub (hconv b (ha.trans_le hab)))
    rwa [sub_self, ENNReal.ofReal_zero] at h
  have hslab := thm1569_eventually_slab htol (show 0 < 2 * b by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hslab] with k hk
  exact hband Y (Z (φ k)) a b ha hab hk

/-! ## The glue -/

variable (E) in
/-- **`hT` closed over CSR`(n, 3)`, (T-1a) and (T-2)**: (T-1) proved above, (T-3) proved. -/
theorem thm1569Tensor_of_csrThree_children
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3)
    (hband : Thm1569RowTensorBandStatement.{u} E)
    (hpass : Thm1569TensorLimitPassageStatement.{u} E) :
    Thm1569TensorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  exact thm1569SolitonEq_of_frame (hpass Y Z hlim φ R C hZ hW x₀ hx₀
    (thm1569RowTensorL2_of_csrThree E hcsr hband Y Z hlim φ R C hZ hW x₀ hx₀ W hB))

/-- **`hT` in the binder shape of `thm1569_four_coneALE`**, over its own binder CSR`(n, 3)` and
the open children (T-1a), (T-2) in every dimension. -/
theorem thm1569Tensor_euclidean_of_csrThree_children
    (hcsr3 : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3)
    (hband : ∀ (n : ℕ) [NeZero n],
      Thm1569RowTensorBandStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hpass : ∀ (n : ℕ) [NeZero n],
      Thm1569TensorLimitPassageStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{u} (EuclideanSpace ℝ (Fin n)) :=
  fun n _ => thm1569Tensor_of_csrThree_children (EuclideanSpace ℝ (Fin n)) hcsr3 (hband n)
    (hpass n)

end RicciFlow.Bamler.Structure
