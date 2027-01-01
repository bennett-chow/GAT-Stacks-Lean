/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierGen
import RicciFlow.Bamler.Structure.ConeLimitCentred

/-! # hLim general-`n` port, row 2: the floor pack `Φ` and the Gen hypothesis bundle

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7078–7150; hypotheses (i) and (v) at lines 7078–7092). Plan
`the project notes`, §2 row 2 and §3.

**The floor is a parameter.** No proved node of the hLim tree inspects the fiber floor or the
selected fiber (plan §1b). An F-node is therefore stated once over an abstract floor pack
`Φ : FiberFloorPack E k`, a predicate on (row `X`, coordinates `y`, time `s`, centre `p`,
radius `D`), with the premise `∀ i, Φ (X i) (y i) (s i) (p i) (D i)`. Two packs:

* `fiberFloorGen` (`Φ_Gen`, faithful to the source, §1a): some value `a ∈ (-1, 1)ᵏ` whose
  fiber `y(s, ·)⁻¹(a)` is regular (`RegularSplitFiber`) and carries the intrinsic floor
  (`IntrinsicFiberFloorAtGen`);
* `fiberFloorFour` (`Φ_4`, `k = 2`): a selected `RegularTimeTwoScalarFiber` at time `s`
  with the n=4 floor `IntrinsicFiberFloorAt`.

**The bundle.** `CentredSplitRowsGen n Φ A X y s p B δ D` collects the fifteen row premises of
`CentredSplitStaticEntropyLimitStatementGen` (`Prop173FrontierGen.lean`), with the two fiber
premises (and the value `a`) replaced by the single field `floor` for `Φ`.
`CentredSplitStaticEntropyLimitBundledGen E n Φ` is the statement over the bundle.

Proved here:

* `CentredSplitRowsGen.mono`, `centredSplitStaticEntropyLimitBundledGen_anti`: change of pack
  along an implication `Φ → Ψ` (the bundled statement is antitone in `Φ`);
* `centredSplitStaticEntropyLimitStatementGen_iff_bundled`: the frozen curried `…StatementGen`
  is the bundled statement at `fiberFloorGen` (the flat wrapper of row 25);
* `centredSplitRowsGen_four_of_fiber`: the n=4 premises with a selected fiber `z` give the
  bundle at `n = 4`, `Φ = fiberFloorFour`, `s i = (z i).time`.

**Design decisions (for rows 3–10, 19, 22 and later).**

1. `FiberFloorPack E k` is the `Prop`-valued function type in plan §3; packs are plain
   functions, not structures, so a node is generic by taking `(Φ : FiberFloorPack.{u} E k)`.
2. The bundle is indexed by `n` with `k = n - 2` coordinates (as the frozen `…StatementGen`),
   and takes `s : ℕ → ℝ` directly (the n=4 `(z i).time` is supplied by the bridge). The value
   `a` is not a binder of the bundle: it lives inside `fiberFloorGen`, together with its range
   condition `a ∈ (-1, 1)ᵏ`.
3. Field names and order follow the premises of `…StatementGen` one to one, so curried
   statements unpack by `⟨…⟩` and the bundle by field projection.
4. Only `Φ`-generic composites should be proved; a leaf needing the floor (A1, and
   conservatively the pole Laplacian bound) is stated at `fiberFloorGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Floor packs -/

/-- **A fiber floor pack** with `k` coordinates: a predicate on a row `X`, its coordinates
`y`, a time `s`, a centre `p` and a radius `D` (plan §3). -/
abbrev FiberFloorPack (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) : Type (max (u + 1) uE) :=
  ∀ X : ClosedUnitRicciSource.{u} E, (Fin k → ℝ → X.data.M → ℝ) → ℝ → X.data.M → ℝ → Prop

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Φ_Gen`, the source floor** (`Lem_improve_rrm_10` (i), (v)): some value
`a ∈ (-1, 1)ᵏ` has a regular fiber `y(s, ·)⁻¹(a)` through `p` on which the intrinsic
`D`-ball around `p` has `r_Rm ≥ 1/2`. -/
def fiberFloorGen (k : ℕ) : FiberFloorPack.{u} E k := fun X y s p D =>
  ∃ a : Fin k → ℝ, (∀ j, a j ∈ Ioo (-1 : ℝ) 1) ∧ RegularSplitFiber X y s a ∧
    IntrinsicFiberFloorAtGen X y s a p D

/-- **`Φ_4`, the dimension-four floor**: a selected regular two-scalar fiber `z` at time `s`
with the nested-level floor `IntrinsicFiberFloorAt` around `p`. -/
def fiberFloorFour : FiberFloorPack.{u} E 2 := fun X y s p D =>
  ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞)
    (z : RegularTimeTwoScalarFiber (n := 2)
      (fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e) (y 0) (y 1) w T₀ L),
    z.time = s ∧ IntrinsicFiberFloorAt X e y w T₀ L z p D

/-- Unfolding `fiberFloorGen`. -/
theorem fiberFloorGen_iff {k : ℕ} {X : ClosedUnitRicciSource.{u} E}
    {y : Fin k → ℝ → X.data.M → ℝ} {s : ℝ} {p : X.data.M} {D : ℝ} :
    fiberFloorGen k X y s p D ↔ ∃ a : Fin k → ℝ, (∀ j, a j ∈ Ioo (-1 : ℝ) 1) ∧
      RegularSplitFiber X y s a ∧ IntrinsicFiberFloorAtGen X y s a p D :=
  Iff.rfl

/-- Unfolding `fiberFloorFour`. -/
theorem fiberFloorFour_iff {X : ClosedUnitRicciSource.{u} E}
    {y : Fin 2 → ℝ → X.data.M → ℝ} {s : ℝ} {p : X.data.M} {D : ℝ} :
    fiberFloorFour X y s p D ↔ ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
      (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞)
      (z : RegularTimeTwoScalarFiber (n := 2)
        (fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e) (y 0) (y 1) w T₀ L),
      z.time = s ∧ IntrinsicFiberFloorAt X e y w T₀ L z p D :=
  Iff.rfl

/-! ## The Gen hypothesis bundle -/

/-- **The row premises of the centred static entropy limit in dimension `n`**, with the fiber
floor abstracted to the pack `Φ`. The fields are the premises of
`CentredSplitStaticEntropyLimitStatementGen` in order, except that the value `a`, its range,
`RegularSplitFiber` and `IntrinsicFiberFloorAtGen` are replaced by `floor`. -/
structure CentredSplitRowsGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) (A : ℝ)
    (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (s : ℕ → ℝ) (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ)
    (δ D : ℕ → ℝ) : Prop where
  tol_pos : ∀ i, 0 < δ i
  tol_tendsto : Tendsto δ atTop (𝓝 0)
  tol_le : ∀ i, δ i ≤ 1 / 100
  radius_tendsto : Tendsto D atTop atTop
  det_ne : ∀ i, (B i).det ≠ 0
  regular : ∀ i, Icc (splittingStart (s i) (δ i) 1) (s i + 100) ⊆ (X i).domain.regular
  kernel_start : ∀ i, (X i).kernelStart ≤ splittingStart (s i) (δ i) 1
  pole_after : ∀ i, s i + 100 ≤ (X i).time
  smooth : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (s i) (δ i) 1) (s i + 1) ×ˢ univ)
  heat : ∀ i j, ∀ s' ∈ Icc (splittingStart (s i) (δ i) 1) (s i + 1), ∀ x,
    HasDerivWithinAt (fun s' => y i j s' x)
      (sliceLaplacian (X i).data.S.base.metric s' (y i j s') x)
      (Icc (splittingStart (s i) (δ i) 1) (s i + 1)) s'
  entropy_lower : ∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (s i) (δ i) 1) (s i) (p i)
  centre_radius : ∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (s i)
  split : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (s i) (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))
  static : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (s i) (δ i) 1 (p i)
  floor : ∀ i, Φ (X i) (y i) (s i) (p i) (D i)

/-- **The centred static entropy limit in dimension `n`, over the floor pack `Φ`.** For
`Φ = fiberFloorGen (n - 2)` this is `CentredSplitStaticEntropyLimitStatementGen`
(`centredSplitStaticEntropyLimitStatementGen_iff_bundled`). -/
def CentredSplitStaticEntropyLimitBundledGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (Φ : FiberFloorPack.{u} E (n - 2)) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
    Nonempty (CentredSplitStaticEntropyLimitGen n (n - 2) X
      (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (s i) (p i)))
      p s)

/-! ## Change of floor pack -/

/-- The bundle is monotone in the floor pack. -/
theorem CentredSplitRowsGen.mono {n : ℕ} {Φ Ψ : FiberFloorPack.{u} E (n - 2)}
    (hΦΨ : ∀ X y s p D, Φ X y s p D → Ψ X y s p D) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {s : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ}
    {δ D : ℕ → ℝ} (h : CentredSplitRowsGen n Φ A X y s p B δ D) :
    CentredSplitRowsGen n Ψ A X y s p B δ D :=
  { h with floor := fun i => hΦΨ _ _ _ _ _ (h.floor i) }

/-- The bundled statement is antitone in the floor pack: a stronger pack is a weaker
premise. -/
theorem centredSplitStaticEntropyLimitBundledGen_anti {n : ℕ}
    {Φ Ψ : FiberFloorPack.{u} E (n - 2)} (hΦΨ : ∀ X y s p D, Φ X y s p D → Ψ X y s p D)
    (h : CentredSplitStaticEntropyLimitBundledGen.{u} E n Ψ) :
    CentredSplitStaticEntropyLimitBundledGen.{u} E n Φ :=
  fun hdim hn hW A X y s p B δ D hrows =>
    h hdim hn hW A X y s p B δ D (hrows.mono hΦΨ)

/-! ## The flat wrapper -/

/-- **The frozen curried statement is the bundled statement at the source floor.** -/
theorem centredSplitStaticEntropyLimitStatementGen_iff_bundled {n : ℕ} :
    CentredSplitStaticEntropyLimitStatementGen.{u} E n ↔
      CentredSplitStaticEntropyLimitBundledGen.{u} E n (fiberFloorGen (n - 2)) := by
  constructor
  · intro hS hdim hn hW A X y s p B δ D hrows
    have hf := fun i => fiberFloorGen_iff.mp (hrows.floor i)
    choose a ha hfib hfloor using hf
    exact hS hdim hn hW A X y s a p B δ D hrows.tol_pos hrows.tol_tendsto hrows.tol_le
      hrows.radius_tendsto hrows.det_ne ha hrows.regular hrows.kernel_start
      hrows.pole_after hrows.smooth hrows.heat hrows.entropy_lower hrows.centre_radius
      hrows.split hrows.static hfib hfloor
  · intro hB hdim hn hW A X y s a p B δ D hδ hδt hδle hD hdet ha hreg hker hpole hsm hheat
      hent hrad hsplit hstat hfib hfloor
    exact hB hdim hn hW A X y s p B δ D
      ⟨hδ, hδt, hδle, hD, hdet, hreg, hker, hpole, hsm, hheat, hent, hrad, hsplit, hstat,
        fun i => fiberFloorGen_iff.mpr ⟨a i, ha i, hfib i, hfloor i⟩⟩

/-- The flat wrapper: the bundled statement at the source floor gives the frozen curried
`CentredSplitStaticEntropyLimitStatementGen`. -/
theorem centredSplitStaticEntropyLimitStatementGen_of_bundled {n : ℕ}
    (h : CentredSplitStaticEntropyLimitBundledGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredSplitStaticEntropyLimitStatementGen.{u} E n :=
  centredSplitStaticEntropyLimitStatementGen_iff_bundled.mpr h

/-! ## The dimension-four premises -/

/-- **The n=4 premises give the bundle at `Φ_4`.** The premises of
`CentredSplitStaticEntropyLimitStatement` with a selected fiber `z i` are
`CentredSplitRowsGen 4 fiberFloorFour` at the times `s i = (z i).time`. -/
theorem centredSplitRowsGen_four_of_fiber {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
    {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
    {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i)}
    {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}
    (hδ : ∀ i, 0 < δ i) (hδt : Tendsto δ atTop (𝓝 0)) (hδle : ∀ i, δ i ≤ 1 / 100)
    (hD : Tendsto D atTop atTop) (hdet : ∀ i, (B i).det ≠ 0)
    (hreg : ∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆
      (X i).domain.regular)
    (hker : ∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1)
    (hpole : ∀ i, (z i).time + 100 ≤ (X i).time)
    (hsm : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
        (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s)
    (hent : ∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      (splittingStart (z i).time (δ i) 1) (z i).time (p i))
    (hrad : ∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time)
    (hsplit : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time
      (δ i) 1 (p i)
      (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))))
    (hstat : ∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1
      (p i))
    (hfloor : ∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i)
      (D i)) :
    CentredSplitRowsGen 4 fiberFloorFour A X y (fun i => (z i).time) p B δ D :=
  ⟨hδ, hδt, hδle, hD, hdet, hreg, hker, hpole, hsm, hheat, hent, hrad, hsplit, hstat,
    fun i => fiberFloorFour_iff.mpr ⟨e i, w i, T₀ i, L i, z i, rfl, hfloor i⟩⟩

end RicciFlow.Bamler.Structure
