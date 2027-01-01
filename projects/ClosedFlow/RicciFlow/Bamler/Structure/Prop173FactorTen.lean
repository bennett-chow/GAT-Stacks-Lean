/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173Skeleton
import RicciFlow.Bamler.Structure.PotentialRadiusPointPicking
import RicciFlow.Bamler.Structure.PotentialSublevelEntropy
import RicciFlow.Bamler.Structure.ScaleNormalizedStatic
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Geometry.Metric.FiniteComponentChains

/-! # Point picking and the factor-ten improvement on the selected fibers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Lem_curv_bound_slice` (line 6981) on the fibers selected in the proof of
Proposition 17.3: `Cl_Y_prime_F`, `Cl_rprime_A` (line 6774),
`Cl_r_pp_point_picking` and `Lem_improve_rrm_10` (line 7078).
See the project notes, "Selecting a low-radius
point on the fiber" and "From the picked point to the tenfold radius".

The frozen `SelectedFiberFactorTenStatement` is proved here over four named
children, one per paper step:

1. `PotentialSublevelEntropyFloorStatement` (`Cl_Y_prime_F`): an entropy floor
   at fiber points with bounded potential, at every age `≤ 1/10`;
2. `UnitSlicePotentialLowerStatement`: a uniform lower bound for the potential
   on the slices `[-2,-1]` (used for the oscillation at large scales);
3. `PassingPointSplittingStaticStatement` (`Cl_rprime_A`): passing the stopping
   test gives a strong splitting with `det ≥ 1/2` and scale-normalized
   staticity at every scale `≤ 1/10`;
4. `FactorTenImprovementStatement` (`Lem_improve_rrm_10`).

The point picking (`Cl_r_pp_point_picking`) is proved here, on a possibly
disconnected compact fiber, from the proved compact maximization and chains.
The oscillation (`Prop_Slicing_c`) is the hypothesis
`SelectedFiberOscillationBound` of the frozen statement.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Point picking on a possibly disconnected compact fiber -/

section PointPicking
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- `exists_actual_potential_radius_point_picking` without connectedness of the
fiber: the intrinsic chains are taken in the connected component of the picked
point (`exists_short_intrinsic_chain_in_component`). -/
theorem exists_actual_potential_radius_point_picking_of_compact
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (hs : s ∈ D.carrier) (pole : M)
    {F₀ Fiber : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace Fiber] [ChartedSpace F₀ Fiber] [IsManifold 𝓘(ℝ, F₀) ∞ Fiber]
    [CompactSpace Fiber] [T2Space Fiber]
    (gFiber : SmoothRiemannianMetric 𝓘(ℝ, F₀) Fiber) (ι : Fiber → M) (hι : Continuous ι)
    {C F D₀ : ℝ} (hC : 0 ≤ C) (hD : 0 < D₀)
    (hosc : ∀ z z' : Fiber, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      riemannianEDistOf gFiber z z' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ C * h ^ (1 / 4 : ℝ))
    (p : Fiber) (hF : kernelPotential S.base.metric K s T pole (ι p) ≤ F)
    (hbad : curvatureRadius S (ι p) s <
      ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀)) :
    ∃ q : Fiber,
      Real.exp (-F / 4) / 2 <
        Real.exp (-kernelPotential S.base.metric K s T pole (ι q) / 4) ∧
      curvatureRadius S (ι q) s ≤ curvatureRadius S (ι p) s ∧
      curvatureRadius S (ι q) s <
        ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀) ∧
      ∀ z : Fiber, riemannianEDistOf gFiber q z <
        ENNReal.ofReal (D₀ * (curvatureRadius S (ι q) s).toReal) →
        (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal := by
  let c := Real.exp (-F / 4) / 2
  let m : ℕ := Nat.ceil (20 * D₀) + 1
  let α := c / (20 * (m : ℝ) * (C + 1))
  let σ := potentialRadiusPointPickingThreshold C F D₀
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmpos : 0 < (m : ℝ) := by dsimp only [m]; positivity
  have hm : 20 * D₀ < (m : ℝ) := by
    have hh := Nat.le_ceil (20 * D₀)
    dsimp only [m]
    push_cast
    linarith only [hh]
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hα : 0 < α := div_pos hc (mul_pos (mul_pos (by norm_num) hmpos) hC1)
  have hσ : σ ∈ Ioc (0 : ℝ) (1 / 10) :=
    potentialRadiusPointPickingThreshold_mem hC F D₀
  have hfinite : curvatureRadius S (ι p) s ≠ ⊤ := ne_top_of_lt hbad
  obtain ⟨q, hwq, hqp, huq, hweighted, hcompare⟩ :=
    exists_actual_potential_radius_weighted_selection S hS hi hreg hK has hsT hTb hs pole
      ι hι p hF hfinite
  let R := (curvatureRadius S (ι q) s).toReal
  let w := kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)
  have hRqfin : curvatureRadius S (ι q) s ≠ ⊤ := ne_top_of_le_ne_top hfinite hqp
  have hR : 0 < R := ENNReal.toReal_pos (curvatureRadius_pos S hS hs (ι q)).ne' hRqfin
  have hw : 0 < w := hwq
  have hratio : 0 < w / c := div_pos hw hc
  have hpσ : (curvatureRadius S (ι p) s).toReal < σ := by
    have hh := (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mpr hbad
    change (curvatureRadius S (ι p) s).toReal < (ENNReal.ofReal σ).toReal at hh
    rw [ENNReal.toReal_ofReal hσ.1.le] at hh
    exact hh
  have hσα : σ ≤ α ^ 4 := min_le_right _ _
  have hRfour : R < (α * (w / c)) ^ 4 := by
    calc
      R ≤ (curvatureRadius S (ι p) s).toReal * (w / c) ^ 4 := hweighted
      _ < σ * (w / c) ^ 4 := mul_lt_mul_of_pos_right hpσ (pow_pos hratio 4)
      _ ≤ α ^ 4 * (w / c) ^ 4 := mul_le_mul_of_nonneg_right hσα (pow_nonneg hratio.le 4)
      _ = _ := (mul_pow _ _ _).symm
  have hRσ : R < σ :=
    (ENNReal.toReal_le_toReal hRqfin hfinite).mpr hqp |>.trans_lt hpσ
  let root := (R / 2) ^ (1 / 4 : ℝ)
  have hroot : 0 ≤ root := Real.rpow_nonneg (by linarith only [hR]) _
  have hrootfour : root ^ 4 = R / 2 := by
    have hh := Real.rpow_inv_natCast_pow (n := 4) (by linarith only [hR] : 0 ≤ R / 2)
      (by decide : (4 : ℕ) ≠ 0)
    norm_num only [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at hh
    exact hh
  have hrootlt : root < α * (w / c) := by
    apply (pow_lt_pow_iff_left₀ hroot (mul_pos hα hratio).le (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hrootfour]
    exact (by linarith only [hR] : R / 2 ≤ R).trans_lt hRfour
  let L := C * root
  have hL : 0 ≤ L := mul_nonneg hC hroot
  have hbudget : (m : ℝ) * L < (1 - (9 / 10 : ℝ)) * w := by
    have hcoef : C / (20 * (C + 1)) < (1 / 10 : ℝ) := by
      apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 20) hC1)).mpr
      nlinarith only [hC]
    calc
      (m : ℝ) * L ≤ (m : ℝ) * (C * (α * (w / c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrootlt.le hC) hmpos.le
      _ = (C / (20 * (C + 1))) * w := by
        dsimp only [α]
        field_simp [hc.ne', hmpos.ne', hC1.ne']
      _ < (1 / 10 : ℝ) * w := mul_lt_mul_of_pos_right hcoef hw
      _ = _ := by ring
  have hosc' (z z' : Fiber)
      (hz : R / 2 ≤ (curvatureRadius S (ι z) s).toReal)
      (hu : c < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4))
      (hd : riemannianEDistOf gFiber z z' < ENNReal.ofReal (R / 20)) :
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ L := by
    have hsmall : R / 2 ≤ (1 / 10 : ℝ) := by linarith only [hRσ, hσ.2, hR]
    apply hosc z z' (R / 2) ⟨by linarith only [hR], hsmall⟩ hz hu
    simpa only [show R / 2 / 10 = R / 20 by ring] using hd
  refine ⟨q, huq, hqp, hqp.trans_lt hbad, ?_⟩
  intro z hz
  obtain ⟨x, hx, hxm, hstep⟩ := RicciFlow.Geometry.Metric.exists_short_intrinsic_chain_in_component
    gFiber q z hD hR hz m hm
  have hh := actual_potential_radius_half_bound_along_chain S K s T pole F gFiber ι q
    hR hwq hcompare (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num) hL hosc' m hbudget x hx
    hstep m le_rfl
  simpa only [hxm] using hh.2

end PointPicking

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Children -/

/-- **Child (`Cl_Y_prime_F`).** On normalized rows, a potential cutoff `G` gives
one entropy floor at every point of the slices `[-2,-1]` with potential `≤ G`, at
every age `≤ 1/10`. The age `1/10` is `ClosedUnitRicciSource.entropy_lower_on_potential_sublevel`;
smaller ages follow from monotonicity of the Nash entropy. -/
def PotentialSublevelEntropyFloorStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ A G : ℝ, ∃ Y : ℝ,
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y → ∀ i, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : (X i).data.M,
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    ∀ τ ∈ Ioc (0 : ℝ) (1 / 10),
      -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t - τ) t x

/-- **Child (potential lower bound).** On normalized rows the potential of the
pole kernel is bounded below on the slices `[-2,-1]` by a constant depending only
on the entropy budget (Gaussian upper bound for the kernel). -/
def UnitSlicePotentialLowerStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ A : ℝ, ∃ B : ℝ,
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y → ∀ i, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : (X i).data.M,
    -B ≤ kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x

/-- **Child (`Cl_rprime_A`).** For a potential cutoff `G` and a target tolerance
`ε ≤ 1/4` there is a stopping ceiling `σbar` such that, for every stopping
parameter `σ ≤ σbar` and every range `rmin`, on late normalized rows every point of
the slices `[-2,-1]` with potential `≤ G` that passes the stopping test has, at
every scale `r ≤ 1/10`, a transformation `B` with `det B ≥ 1/2` (lower triangular
with diagonal `≥ 1 - ε` in the source) making the shifted pair a strong
`(2, ε, r)`-splitting map, and is scale-normalized `(ε, r)`-static. Above `rmin`
this is the start of the Transformation Theorem on late rows. -/
def PassingPointSplittingStaticStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A G ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 4) → ∃ σbar : ℝ, 0 < σbar ∧
  ∀ σ ∈ Ioc (0 : ℝ) σbar, ∀ rmin ∈ Ioc (0 : ℝ) (1 / 10),
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ),
  NormalizedTwoSplitRows A X δ y →
  ∀ᶠ i in atTop, ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : (X i).data.M,
    kernelPotential (X i).data.S.base.metric (X i).kernel t 0 (X i).data.basepoint x ≤ G →
    noStrictStoppingFailure (X i) (y i) σ rmin t x →
    ∀ r ∈ Ioc (0 : ℝ) (1 / 10), ∃ B : Matrix (Fin 2) (Fin 2) ℝ, 1 / 2 ≤ B.det ∧
      IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel t ε r x
        (splittingLinearAction B (poleShiftedCoordinates (y i) t x)) ∧
      IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel t ε r x

/-- **Child (`Lem_improve_rrm_10`).** For an entropy bound `Y` there are `D` and
`εbar ≤ 1/100` such that for `ε ≤ εbar`: if a point `q` of a regular two-scalar fiber of
the original pair `y` at time `t` has entropy `≥ -Y` at age `ε⁻¹ r²`, curvature
radius `≥ r`, a transformation `B(y - y(q))` (with `det B ≠ 0`, so the fiber is
the level set of the transformed map through `q`) that is a strong
`(2, ε, r)`-splitting map at `(q, t)`, scale-normalized `(ε, r)`-staticity, heat
coordinates on `[t - ε⁻¹ r², t + r²]`, and curvature radius `≥ r/2` on the
intrinsic `D r`-ball of the fiber, then the curvature radius at `q` is `≥ 10 r`. -/
def FactorTenImprovementStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → ∀ Y : ℝ, ∃ D εbar : ℝ, 0 < D ∧ 0 < εbar ∧ εbar ≤ 1 / 100 ∧
  ∀ ε ∈ Ioc (0 : ℝ) εbar,
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : Fin 2 → ℝ → X.data.M → ℝ) (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞),
    let g := fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e
    ∀ z : RegularTimeTwoScalarFiber (n := 2) g (y 0) (y 1) w T₀ L,
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : X.data.M // y 0 z.time x = z.first} => y 1 z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∀ (q : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second})
      (r : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
    0 < r → B.det ≠ 0 →
    Icc (splittingStart z.time ε r) (z.time + 100 * r ^ 2) ⊆ X.domain.regular →
    X.kernelStart ≤ splittingStart z.time ε r → z.time + 100 * r ^ 2 ≤ X.time →
    (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y j))
      (Icc (splittingStart z.time ε r) (z.time + r ^ 2) ×ˢ univ)) →
    (∀ j, ∀ s ∈ Icc (splittingStart z.time ε r) (z.time + r ^ 2), ∀ x,
      HasDerivWithinAt (fun s => y j s x) (sliceLaplacian X.data.S.base.metric s (y j s) x)
        (Icc (splittingStart z.time ε r) (z.time + r ^ 2)) s) →
    -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart z.time ε r)
      z.time q.1.1 →
    ENNReal.ofReal r ≤ curvatureRadius X.data.S q.1.1 z.time →
    IsStrongSplittingMap X.data.S.base.metric X.kernel z.time ε r q.1.1
      (splittingLinearAction B (poleShiftedCoordinates y z.time q.1.1)) →
    IsScaleNormalizedAlmostStatic X.data.S X.kernel z.time ε r q.1.1 →
    (∀ p : {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second},
      riemannianEDistOf gFiber q p < ENNReal.ofReal (D * r) →
      ENNReal.ofReal (r / 2) ≤ curvatureRadius X.data.S p.1.1 z.time) →
    ENNReal.ofReal (10 * r) ≤ curvatureRadius X.data.S q.1.1 z.time

/-! ## The two proved children -/

/-- `Cl_Y_prime_F` at every age `≤ 1/10`: the age `1/10` is
`ClosedUnitRicciSource.entropy_lower_on_potential_sublevel`, and the pointed Nash
entropy is antitone in the age. -/
theorem potentialSublevelEntropyFloor : PotentialSublevelEntropyFloorStatement.{u} E := by
  intro hdim A G
  refine ⟨potentialSublevelEntropyBudget A G, ?_⟩
  intro X δ y hrows i t ht x hx τ hτ
  have htime := hrows.time_eq i
  have hy : Real.exp (-G / 4) / 2 ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
      (X i).kernel t 0 (X i).data.basepoint x / 4) := by
    have h1 : Real.exp (-G / 4) ≤ Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel t 0 (X i).data.basepoint x / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hx])
    linarith only [h1, Real.exp_pos (-G / 4)]
  have h0 := (X i).entropy_lower_on_potential_sublevel hdim A G htime
    ⟨hrows.tolerance_pos i, hrows.tolerance_le i⟩
    (by rw [htime]; exact hrows.kernel_start i) (by rw [htime]; exact hrows.regular i)
    (hrows.entropy i) (hrows.static i) ht x hy
  have hδ := hrows.tolerance_pos i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hrows.tolerance_le i]
  have hks : (X i).kernelStart ≤ -4 := by
    have hh := hrows.kernel_start i
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (X i).kernelStart t ⊆ (X i).domain.regular :=
    fun s hs => hJ ⟨hs.1.le, hs.2.le.trans (by linarith only [ht.2])⟩
  have hcarrier : Icc (X i).kernelStart t ⊆ (X i).domain.carrier :=
    fun s hs => (X i).domain.regular_subset (hJ ⟨hs.1, hs.2.trans (by linarith only [ht.2])⟩)
  have hn : 0 < Module.finrank ℝ E := by omega
  have hmono := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution hK hg
    (by linarith only [ht.2] : t ≤ 0) hflow hcarrier hn x
  have hcmp := hmono ⟨hτ.1, by linarith only [hτ.2, hks, ht.1]⟩
    ⟨by norm_num, by linarith only [hks, ht.1]⟩ hτ.2
  exact h0.trans hcmp

/-- The pole entropy floor at the ages `[1,3]` of a normalized row (the two-scale
Nash comparison, as in `entropy_lower_on_potential_sublevel`). -/
private theorem normalizedRow_pole_entropy_floor (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (hrows : NormalizedTwoSplitRows A X δ y)
    (i : ℕ) (v : ℝ) (hv : v ∈ Icc (1 : ℝ) 3) :
    -(A + 10) ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (-v) 0
      (X i).data.basepoint := by
  let S := (X i).data.S
  have htime := hrows.time_eq i
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ4]
  have ha4 : (X i).kernelStart ≤ -4 := by
    have hh := hrows.kernel_start i
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (X i).kernelStart 0 ⊆ (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc (X i).kernelStart 0 ⊆ (X i).domain.carrier :=
    hJ.trans (X i).domain.regular_subset
  have hn : 0 < Module.finrank ℝ E := by omega
  have hR (s : ℝ) (hs : s ∈ Icc (-3 : ℝ) (-1)) (x : (X i).data.M) :
      -1 ≤ metricScalarAt (S.base.metric s) x := by
    have hband : s ∈ Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hs.1, hs.2, hinv, hδ4]
    have hh := (hrows.static i).scalar_lower s hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ4] : (-1 : ℝ) ≤ -δ i).trans hh
  have hh := pointedNashEntropy_two_scale S (X i).data.isSolution hK hg le_rfl hflow hcarrier
    hn (by norm_num : (0 : ℝ) < 1) hv.1
    (by linarith only [ha4, hv.2] : v ≤ 0 - (X i).kernelStart) (X i).data.basepoint
    (fun x => show (-1 : ℝ) ≤ S.scalar (0 - v) x by
      simpa only [SolutionOn.scalar, SolutionFamily.scalar, zero_sub] using
        hR (-v) ⟨by linarith only [hv.2], by linarith only [hv.1]⟩ x)
  simp only [SolutionOn.family, hdim, Nat.cast_ofNat, div_one, zero_sub] at hh
  have hq : v * (1 - 2 * (-1 : ℝ) / 4 * (v - 1)) ≤ 6 := by
    nlinarith only [hv.1, hv.2, mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)]
  have hlog := (Real.log_le_log hh.1 hq).trans
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6))
  have hN' : -A ≤ pointedNashEntropy S.base.metric (X i).kernel (-1) 0 (X i).data.basepoint := by
    simpa only [ClosedUnitRicciSource.entropy, htime, zero_sub, S] using hrows.entropy i
  norm_num only [show (4 : ℝ) / 2 = 2 by norm_num] at hh hlog
  linarith only [hh.2.1, hlog, hN']

/-- The potential lower bound on the slices `[-2,-1]` of normalized rows, from the
inner-slab bound `kernelPotential_ge_on_inner_slab` at radius `11/10`. -/
theorem unitSlicePotentialLower : UnitSlicePotentialLowerStatement.{u} E := by
  intro hdim A
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  refine ⟨weightedPotentialLowerConstant (Module.finrank ℝ E) (A + 10), ?_⟩
  intro X δ y hrows i t ht x
  have htime := hrows.time_eq i
  have hδ := hrows.tolerance_pos i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hrows.tolerance_le i]
  have ha4 : (X i).kernelStart ≤ -4 := by
    have hh := hrows.kernel_start i
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo (X i).kernelStart 0 ⊆ (X i).domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc (X i).kernelStart 0 ⊆ (X i).domain.carrier :=
    hJ.trans (X i).domain.regular_subset
  have hN := normalizedRow_pole_entropy_floor hdim hrows i (2 * (11 / 10 : ℝ) ^ 2)
    ⟨by norm_num, by norm_num⟩
  exact kernelPotential_ge_on_inner_slab (X i).data.S (X i).data.isSolution hflow hcarrier hg hK
    (r := 11 / 10) (by norm_num; linarith only [ha4]) (by norm_num) le_rfl
    ⟨by norm_num; linarith only [ht.1], by linarith only [ht.2]⟩ (X i).data.basepoint
    (by simpa only [zero_sub] using hN) x

/-! ## Assembly -/

/-- The quarter-power form of the slice oscillation bound at scales `h ≤ 1`, once
`det B ≥ 1/2`. -/
private theorem slice_oscillation_quarter_le {K0 a X0 L' d h : ℝ} (hK0 : 0 ≤ K0)
    (ha : 0 < a) (hX0 : 0 ≤ X0) (hL' : 0 ≤ L') (hd : 1 / 2 ≤ d) (hh : 0 < h) (h1 : h ≤ 1) :
    K0 * (a * h) ^ (1 / 2 : ℝ) * (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ) ≤
      (K0 * a ^ (1 / 2 : ℝ) * (X0 * ((1 / 256 : ℝ) * 4 * L')) ^ (1 / 4 : ℝ)) *
        h ^ (1 / 4 : ℝ) := by
  have hd0 : 0 < d := by linarith only [hd]
  have h2d : 2 / d ≤ 4 := by
    rw [div_le_iff₀ hd0]
    linarith only [hd]
  have hbase : X0 * ((1 / 256 : ℝ) * (2 / d) * L') ≤ X0 * ((1 / 256 : ℝ) * 4 * L') := by
    apply mul_le_mul_of_nonneg_left _ hX0
    apply mul_le_mul_of_nonneg_right _ hL'
    linarith only [h2d]
  have hbase0 : 0 ≤ X0 * ((1 / 256 : ℝ) * (2 / d) * L') := by positivity
  have hq := Real.rpow_le_rpow hbase0 hbase (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hpow : h ^ (1 / 2 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by norm_num)
  rw [Real.mul_rpow ha.le hh.le]
  have hA : 0 ≤ K0 * a ^ (1 / 2 : ℝ) := mul_nonneg hK0 (Real.rpow_nonneg ha.le _)
  have hP1 : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh.le _
  have hP2 : 0 ≤ (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg hbase0 _
  calc K0 * (a ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ)) *
        (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ)
      = (K0 * a ^ (1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) *
        (X0 * ((1 / 256 : ℝ) * (2 / d) * L')) ^ (1 / 4 : ℝ) := by ring
    _ ≤ (K0 * a ^ (1 / 2 : ℝ)) * h ^ (1 / 4 : ℝ) *
        (X0 * ((1 / 256 : ℝ) * 4 * L')) ^ (1 / 4 : ℝ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hq hP2
      exact mul_nonneg hA (Real.rpow_nonneg hh.le _)
    _ = _ := by ring

/-- A point with `e^{-F/4}/2 < e^{-f/4}` has `f < F + 3`. -/
private theorem lt_add_three_of_half_exp_lt {F f : ℝ}
    (h : Real.exp (-F / 4) / 2 < Real.exp (-f / 4)) : f < F + 3 := by
  have h1 : Real.exp (-F / 4) / 2 = Real.exp (-F / 4 - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log two_pos]
  rw [h1] at h
  have h2 := Real.exp_lt_exp.mp h
  have h3 := Real.log_two_lt_d9
  linarith only [h2, h3]

/-- **`Lem_curv_bound_slice` on the selected fibers over its children.** -/
theorem selectedFiberFactorTen_of_children
    (hYc : PotentialSublevelEntropyFloorStatement.{u} E)
    (hLow : UnitSlicePotentialLowerStatement.{u} E)
    (hPass : PassingPointSplittingStaticStatement.{u} E)
    (hTen : FactorTenImprovementStatement.{u} E) :
    SelectedFiberFactorTenStatement.{u} E := by
  intro hdim hOsc A
  choose Yf hYf using hYc hdim A
  choose Df εf hDf hεf _hεf hTenf using hTen hdim
  have hOsc' := fun A' => hOsc A'
  unfold SelectedFiberOscillationBound at hOsc'
  choose oa oP oQ oη ha hP hQ hη hOscf using hOsc'
  let Ym : ℕ → ℝ := fun m => Yf (m : ℝ)
  let εm : ℕ → ℝ := fun m => min (min (εf (Ym m)) (oη (Ym m))) (1 / 4)
  have hεm : ∀ m, εm m ∈ Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨lt_min (lt_min (hεf _) (hη _)) (by norm_num), min_le_right _ _⟩
  choose σb hσb hPassf using fun m : ℕ => hPass hdim A (m : ℝ) (εm m) (hεm m)
  refine ⟨σb, hσb, ?_⟩
  intro σ rmin hσr X δ y hrows e g4 w C z hpass F
  obtain ⟨B0, hB0⟩ := hLow hdim A
  -- the cutoff index and the constants it fixes
  let m : ℕ := max 1 (Nat.ceil (F + 3))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmF : F + 3 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  let ε := εm m
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 4) := hεm m
  let Y := Ym m
  have hεη : ε ≤ oη Y := (min_le_left _ _).trans (min_le_right _ _)
  have hεf' : ε ≤ εf Y := (min_le_left _ _).trans (min_le_left _ _)
  let Dt := Df Y
  let L' : ℝ := (((2 * (C + 1) + 2 : ℝ≥0) : ℝ))
  have hL' : 0 ≤ L' := NNReal.coe_nonneg _
  let K0 : ℝ := ((Nat.floor (1 / (10 * oa Y)) + 1 : ℕ) : ℝ) *
    RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant
  have hK0 : 0 ≤ K0 :=
    mul_nonneg (Nat.cast_nonneg _)
      RicciFlow.Analysis.Sobolev.twoDimensionalFourthMorreyConstant_nonneg
  let C1 : ℝ := K0 * (oa Y) ^ (1 / 2 : ℝ) *
    (oP Y ^ 2 * oQ Y * ((1 / 256 : ℝ) * 4 * L')) ^ (1 / 4 : ℝ)
  let hs : ℝ := min (1 / 20) (Real.sqrt (ε / 10))
  have hhs : 0 < hs := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith only [hε.1]))
  let Bu : ℝ := Real.exp (B0 / 4)
  let Cosc : ℝ := max C1 (2 * Bu / hs ^ (1 / 4 : ℝ))
  have hCosc : 0 ≤ Cosc := le_max_of_le_right (by positivity)
  let thr := potentialRadiusPointPickingThreshold Cosc F Dt
  have hthr := potentialRadiusPointPickingThreshold_mem hCosc F Dt
  refine ⟨min thr hs, lt_min hthr.1 hhs, ?_⟩
  have hpassm := hpass (m : ℝ)
  simp only [Nat.ceil_natCast, max_eq_right hm1] at hpassm
  filter_upwards [hpassm, hPassf m (σ m) (hσr m).1 (rmin m) (hσr m).2 X δ y hrows]
    with i hpi hAi
  intro x hx1 hx2 hxF
  by_contra hlt
  rw [not_le] at hlt
  -- facts about the row
  have htime := hrows.time_eq i
  have hδ := hrows.tolerance_pos i
  have hδ4 := hrows.tolerance_le i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ4]
  have hst0 : splittingStart 0 (δ i) 1 ≤ -4 := by
    simp only [splittingStart, one_pow, mul_one, zero_sub]
    linarith only [hinv]
  have hend0 : -(1 / 4 : ℝ) ≤ splittingEnd 0 (δ i) 1 := by
    simp only [splittingEnd, one_pow, mul_one, zero_sub]
    linarith only [hδ4]
  have hks : (X i).kernelStart ≤ -4 := (hrows.kernel_start i).trans hst0
  have hJ := hrows.regular i
  have hK : IsEvolvingHeatKernel (X i).data.S.base.metric (X i).kernelStart 0 (X i).kernel := by
    have hh := (X i).isKernel
    rwa [htime] at hh
  have ht : (z i).time ∈ Ioo ((0 : ℝ) - 2) (0 - 1) := (z i).time_mem
  have htIcc : (z i).time ∈ Icc (-2 : ℝ) (-1) :=
    ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have htJ : (z i).time ∈ (X i).domain.carrier :=
    (X i).domain.regular_subset (hJ ⟨by linarith only [hks, ht.1], by linarith only [ht.2]⟩)
  have hpot_le (x' : (X i).data.M) (hu : Real.exp (-F / 4) / 2 < Real.exp
      (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
        (X i).data.basepoint x' / 4)) :
      kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
        (X i).data.basepoint x' ≤ (m : ℝ) := by
    have hh := lt_add_three_of_half_exp_lt hu
    linarith only [hh, hmF]
  -- the fiber with its intrinsic metric
  let _ := regularLevelChartedSpace (z i).firstSmooth (z i).first (z i).firstRegular
  let _ := regularLevelIsManifold (z i).firstSmooth (z i).first (z i).firstRegular
  let gL := regularLevelMetric (g4 i (z i).time) (z i).firstSmooth (z i).first
    (z i).firstRegular
  let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} =>
        y i 1 (z i).time x.1) :=
    (z i).secondSmooth.comp
      (contMDiff_regularLevelInclusion (z i).firstSmooth (z i).first (z i).firstRegular)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second} :=
    regularLevelChartedSpace hhL (z i).second (z i).secondRegular
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second} :=
    regularLevelIsManifold hhL (z i).second (z i).secondRegular
  let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second} :=
    regularLevelMetric gL hhL (z i).second (z i).secondRegular
  have : CompactSpace {x : (X i).data.M // y i 0 (z i).time x = (z i).first} :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (z i).firstSmooth.continuous continuous_const).isCompact
  have : CompactSpace {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
      y i 1 (z i).time x.1 = (z i).second} :=
    isCompact_iff_compactSpace.mp (isClosed_eq hhL.continuous continuous_const).isCompact
  -- the quarter-power oscillation on the fiber (`Prop_Slicing_c` and the potential bound)
  have hosc : ∀ zz zz' : {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
        y i 1 (z i).time x.1 = (z i).second}, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius (X i).data.S zz.1.1 (z i).time).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential (X i).data.S.base.metric
        (X i).kernel (z i).time 0 (X i).data.basepoint zz.1.1 / 4) →
      riemannianEDistOf gFiber zz zz' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint zz.1.1 / 4) -
        Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
          (X i).data.basepoint zz'.1.1 / 4)| ≤ Cosc * h ^ (1 / 4 : ℝ) := by
    intro zz zz' h hh hhr hu hd
    have hfm := hpot_le zz.1.1 hu
    by_cases hsmall : h ≤ hs
    · obtain ⟨B, hBdet, hBs, -⟩ := hAi (z i).time htIcc zz.1.1 hfm
        (hpi zz.1.1 zz.1.2 zz.2 hfm) h hh
      have hh20 : h ≤ 1 / 20 := hsmall.trans (min_le_left _ _)
      have hh2 : h ^ 2 ≤ ε / 10 := by
        have hsq : h ≤ Real.sqrt (ε / 10) := hsmall.trans (min_le_right _ _)
        exact (Real.le_sqrt hh.1.le (by linarith only [hε.1])).mp hsq
      have hage : ε⁻¹ * h ^ 2 ≤ 1 / 10 := by
        rw [inv_mul_le_iff₀ hε.1]
        linarith only [hh2]
      have hstart : -4 ≤ splittingStart (z i).time ε h := by
        simp only [splittingStart]
        linarith only [hage, ht.1]
      have hO := hOscf Y (X i) e (δ i) (y i) htime (by linarith only [hks]) hJ
        (hrows.split i) (z i) zz ε h B ⟨hε.1, hεη⟩ hh (hks.trans hstart)
        (hst0.trans hstart)
        (by nlinarith only [ht.2, hend0, hh.1, hh20])
        (ENNReal.ofReal_le_of_le_toReal hhr)
        (hYf (m : ℝ) X δ y hrows i (z i).time htIcc zz.1.1 hfm (ε⁻¹ * h ^ 2)
          ⟨by have := hε.1; have := hh.1; positivity, hage⟩)
        (by linarith only [hBdet]) hBs zz' hd
      rw [abs_sub_comm] at hO
      refine hO.trans ((slice_oscillation_quarter_le hK0 (ha Y).1
        (by have := hQ Y; positivity) hL' hBdet hh.1
        (by linarith only [hh.2])).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.1.le _)
    · rw [not_le] at hsmall
      have hu1 : Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time
          0 (X i).data.basepoint zz.1.1 / 4) ≤ Bu := by
        apply Real.exp_le_exp.mpr
        linarith only [hB0 X δ y hrows i (z i).time htIcc zz.1.1]
      have hu2 : Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time
          0 (X i).data.basepoint zz'.1.1 / 4) ≤ Bu := by
        apply Real.exp_le_exp.mpr
        linarith only [hB0 X δ y hrows i (z i).time htIcc zz'.1.1]
      have hab : |Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time
            0 (X i).data.basepoint zz.1.1 / 4) -
          Real.exp (-kernelPotential (X i).data.S.base.metric (X i).kernel (z i).time 0
            (X i).data.basepoint zz'.1.1 / 4)| ≤ Bu := by
        rw [abs_sub_le_iff]
        constructor
        · linarith only [hu1, Real.exp_pos (-kernelPotential (X i).data.S.base.metric
            (X i).kernel (z i).time 0 (X i).data.basepoint zz'.1.1 / 4)]
        · linarith only [hu2, Real.exp_pos (-kernelPotential (X i).data.S.base.metric
            (X i).kernel (z i).time 0 (X i).data.basepoint zz.1.1 / 4)]
      have hroot : 0 < hs ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hhs _
      have hmono : hs ^ (1 / 4 : ℝ) ≤ h ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hhs.le hsmall.le (by norm_num)
      have hBu : 0 < Bu := Real.exp_pos _
      have hkey : 2 * Bu ≤ 2 * Bu / hs ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hroot]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
      have hmax : 2 * Bu / hs ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) ≤ Cosc * h ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh.1.le _)
      linarith only [hab, hkey, hmax, hBu]
  -- point picking (`Cl_r_pp_point_picking`)
  have hι : Continuous (fun p : {x : {x : (X i).data.M // y i 0 (z i).time x = (z i).first} //
      y i 1 (z i).time x.1 = (z i).second} => p.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨q, huq, hqp, hqthr, hball⟩ := exists_actual_potential_radius_point_picking_of_compact
    (X i).data.S (X i).data.isSolution (X i).interval (X i).regular hK
    (by linarith only [hks, ht.1] : (X i).kernelStart ≤ (z i).time)
    (by linarith only [ht.2] : (z i).time < 0) le_rfl htJ (X i).data.basepoint
    gFiber (fun p => p.1.1) hι hCosc (hDf Y) hosc ⟨⟨x, hx1⟩, hx2⟩ hxF
    (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  -- the factor-ten improvement at the picked point (`Lem_improve_rrm_10`)
  have hqfin : curvatureRadius (X i).data.S q.1.1 (z i).time ≠ ⊤ := ne_top_of_lt hqthr
  let r := (curvatureRadius (X i).data.S q.1.1 (z i).time).toReal
  have hrpos : 0 < r :=
    ENNReal.toReal_pos (curvatureRadius_pos _ (X i).data.isSolution htJ _).ne' hqfin
  have hrρ : r < min thr hs := by
    have hh : curvatureRadius (X i).data.S q.1.1 (z i).time <
        ENNReal.ofReal (min thr hs) := hqp.trans_lt hlt
    have h2 := (ENNReal.toReal_lt_toReal hqfin ENNReal.ofReal_ne_top).mpr hh
    rwa [ENNReal.toReal_ofReal (lt_min hthr.1 hhs).le] at h2
  have hrs : r < hs := hrρ.trans_le (min_le_right _ _)
  have hr20 : r ≤ 1 / 20 := hrs.le.trans (min_le_left _ _)
  have hr2 : r ^ 2 ≤ ε / 10 := by
    have hsq : r ≤ Real.sqrt (ε / 10) := hrs.le.trans (min_le_right _ _)
    exact (Real.le_sqrt hrpos.le (by linarith only [hε.1])).mp hsq
  have hage : ε⁻¹ * r ^ 2 ≤ 1 / 10 := by
    rw [inv_mul_le_iff₀ hε.1]
    linarith only [hr2]
  have hstart : -4 ≤ splittingStart (z i).time ε r := by
    simp only [splittingStart]
    linarith only [hage, ht.1]
  have hr400 : r ^ 2 ≤ 1 / 400 := by nlinarith only [hr20, hrpos]
  have hfq := hpot_le q.1.1 huq
  obtain ⟨B, hBdet, hBs, hBst⟩ := hAi (z i).time htIcc q.1.1 hfq (hpi q.1.1 q.1.2 q.2 hfq) r
    ⟨hrpos, by linarith only [hr20]⟩
  have hband : Icc (splittingStart (z i).time ε r) ((z i).time + r ^ 2) ⊆
      Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) :=
    Icc_subset_Icc (hst0.trans hstart) (by linarith only [ht.2, hend0, hr400])
  have hten := hTenf Y ε ⟨hε.1, hεf'⟩ (X i) e (y i) (w i) 0 _ (z i) q r B hrpos
    (by linarith only [hBdet] : (0 : ℝ) < B.det).ne'
    (fun s hs' => hJ ⟨hks.trans (hstart.trans hs'.1), by linarith only [hs'.2, ht.2, hr400]⟩)
    (hks.trans hstart) (by rw [htime]; linarith only [ht.2, hr400])
    (fun j => ((hrows.split i).smooth j).mono (prod_mono hband subset_rfl))
    (fun j s hs' x' => ((hrows.split i).heat j s (hband hs') x').mono hband)
    (hYf (m : ℝ) X δ y hrows i (z i).time htIcc q.1.1 hfq (ε⁻¹ * r ^ 2)
      ⟨by have := hε.1; positivity, hage⟩)
    (ENNReal.ofReal_toReal hqfin).le hBs hBst
    (fun p hp => (ENNReal.ofReal_le_ofReal (hball p hp)).trans ENNReal.ofReal_toReal_le)
  rw [← ENNReal.ofReal_toReal hqfin, ENNReal.ofReal_le_ofReal_iff hrpos.le] at hten
  linarith only [hten, hrpos]

/-- **`Lem_curv_bound_slice` on the selected fibers**, over the two open children
`Cl_rprime_A` and `Lem_improve_rrm_10`. -/
theorem selectedFiberFactorTen_of_passing_of_improvement
    (hPass : PassingPointSplittingStaticStatement.{u} E)
    (hTen : FactorTenImprovementStatement.{u} E) :
    SelectedFiberFactorTenStatement.{u} E :=
  selectedFiberFactorTen_of_children potentialSublevelEntropyFloor unitSlicePotentialLower
    hPass hTen


end RicciFlow.Bamler.Structure
