/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBlowDownChartsGenProof
import RicciFlow.Bamler.Structure.HLimGenChartsInitialGeometry
import RicciFlow.Bamler.Structure.CentredSplitStaticLimitGenSplit

/-! # The unit-scale flat core in dimension `n`, split at the paper's steps

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7157). Target: `CentredFlatCoreChartsStatementGen E n`
(`CentredBlowDownChartsGenProof.lean`, job J31), closed here by
`centredFlatCoreChartsGen_of_children` over the dimension-`n` siblings of the three children of
the `n = 4` route (`centredFlatCore_of_children`, `CentredFlatCoreSplitProof.lean`):

* `CentredPastFlatChartsStatementGen E n` (lines 7101–7146, open): past flat charts from `ℝⁿ`
  and orthonormal limit gradients `u : Fin (n - 2) → ℝⁿ` of the splitting coordinates at the
  slice `sᵢ - 1/16`;
* `ForwardFlatChartsStatementGen E n` (line 7147, pseudolocality): already stated and PROVED
  for every `n` (`forwardFlatChartsGen`, `HLimGenChartsInitialGeometry.lean`);
* `CentredForwardCoordinatesStatementGen E n Φ` (lines 7128–7129 at the centre slice, open):
  the coordinate limit moves from `sᵢ - 1/16` to `sᵢ`; stated over an arbitrary floor pack `Φ`
  since the fiber floor plays no role in it.

The assembly is step 5 of the paper route: a rotation `R` of `ℝⁿ` with `R e_{j+2} = u j`
(`exists_rotation_lastGen`), the charts `ψ i = χ i ∘ R`, and the slices `0` and `-1/16`. The
rotation lemmas are the `Fin 4` proofs of `CentredFlatCoreSplitProof.lean` with `Fin n`.

The same three children also close the full flat core `CentredFlatCoreStatementGen E n`
(job J30, `CentredSplitStaticLimitGenSplit.lean`; clauses (a)–(c) of the `n = 4`
`CentredFlatCoreStatement`): `centredFlatCoreGen_of_children`. The target is its clauses (a),
(b) (`centredFlatCoreChartsGen_of_coreGen`), so both trees share one set of leaves.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child A (Gen): the past flat charts** (`Lem_improve_rrm_10`, TeX lines 7101–7146).
Same premises as `CentredFlatCoreChartsStatementGen` (the bundle at the source floor
`fiberFloorGen (n - 2)`). Along a subsequence there are centred charts `χ i : ℝⁿ → M_{φ i}` in
which the metrics converge to the Euclidean metric on the past window `[sᵢ - 1/8, sᵢ - 1/16]`,
and orthonormal `u : Fin (n - 2) → ℝⁿ` such that the splitting coordinates
`B (y - y(pᵢ, sᵢ))` at time `sᵢ - 1/16` converge to `z ↦ ⟪u j, z⟫`.

*Why true.* (Units `r = 1`.) `𝔽`-convergence of the rows (lines 7102–7106); the Claim (lines
7111–7119, `r_Rm(pᵢ, sᵢ) ≥ 1`) gives a regular limit `x∞` of the centres with an unscathed
two-sided neighbourhood; the coordinates converge smoothly on `ℛ` (lines 7128–7129);
`Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2` and `Thm_limit_from_static`
(conclusion (1), valid at `Δ = 2`) split off `ℝ^{n-2}` with `Rm ≡ 0` on the past part
(lines 7130–7135); the floor (`Dᵢ → ∞`) makes the `2`-dimensional fiber through `x∞` complete
and flat, so the component of `ℛ_{(s∞ - 1/4, s∞)}` through `x∞` is the constant flow on
`ℝⁿ/Γ`, and `HKThmNLC` forces `Γ = 1` (lines 7137–7146). Smooth convergence there gives the
charts; the limit coordinates are affine with orthonormal gradients, harmonic, hence constant
along worldlines, and vanish at `x∞`, so they are linear.

*Edge cases (paper check).* `n = 2` (`k = 0`): `u` is the empty family, the coordinate clause
is vacuous, the fiber is the whole slice, and the limit is a complete flat surface with
Euclidean volume growth, i.e. `ℝ²`. `n = 3` (`k = 1`): the fiber `{y = a}` is a surface, the
limit is `ℝ × ℝ²`, and `u 0` is a unit vector.

*Size.* 3–5k lines (the n=4 A splits as A1 `CentredPastFlatLimitChartsStatement`, open, and
A2 `CentredPastLinearCoordinatesStatement`, proved over the `L²`-decay leaves). Ports
`centredPastFlatCharts_of_children` (`CentredFlatCoreKidsProof.lean`). -/
def CentredPastFlatChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M)
      (u : Fin (n - 2) → EuclideanSpace ℝ (Fin n)), Orthonormal ℝ u ∧
      CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ ∧
      FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16) ∧
      LinearCoordinatesConvergeGen (fun i => X (φ i)) n (n - 2) (fun i => s (φ i) - 1 / 16) χ
        (fun i => splittingLinearAction (B (φ i))
          (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i)))) u

/-- **Child C (Gen): the coordinates at the centre slice** (TeX lines 7128–7129 read at the
centre time, after line 7147). The row bundle over any floor pack `Φ`; along any subsequence
with centred charts from `ℝⁿ` converging to the Euclidean metric on the two-sided window
`[sᵢ - 1/8, sᵢ + 1/8]`, if the coordinates at time `sᵢ - 1/16` converge to `z ↦ ⟪u j, z⟫`
with `u` orthonormal, they converge to the same functions at time `sᵢ`.

*Why true.* `Lem_splitting_map_HE_control_beyond` bounds the coordinates on
`P*`-neighbourhoods of `(pᵢ, sᵢ)` with at most linear growth in the chart distance; interior
parabolic estimates for `□ y = 0` on the converging metrics give `C^m` bounds on
`K × [-1/16, 1/16]`; every subsequential limit solves the heat equation on static flat `ℝⁿ`,
equals `⟪u j, ·⟫` at `-1/16` and grows at most linearly, so it is `⟪u j, ·⟫`
(`eq_inner_of_isLinearGrowthHeatSolution`, already dimension-generic); hence the whole sequence
converges at time `0`. The floor is never used, hence the arbitrary `Φ`.

*Edge cases (paper check).* `n = 2` (`k = 0`): both coordinate clauses are vacuous
(`∀ j : Fin 0`), so the statement is trivially true. `n = 3` (`k = 1`): one heat solution of
linear growth on static `ℝ³`, linear at `-1/16`, hence the same linear function at `0`.

*Size.* 1.5–2.5k lines, a port: at `n = 4` it is fully proved
(`centredForwardCoordinates_of_limit` over `centredForwardCoordinateLimit_of_children`,
`centredForwardJointJetBounds_of_L2`, `centredForwardLinearGrowth_of_children`,
`centredForwardHeatDefect_of_jetBounds`); the Gen `P*`/image-`L²` rows exist
(`HLimGenChartImageL2.lean`, `HLimGenPolePStarLinearBound.lean`,
`HLimGenChartWindowPStar.lean`). -/
def CentredForwardCoordinatesStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (Φ : FiberFloorPack.{u} E (n - 2)) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M)
    (u : Fin (n - 2) → EuclideanSpace ℝ (Fin n)), Orthonormal ℝ u →
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
  LinearCoordinatesConvergeGen (fun i => X (φ i)) n (n - 2) (fun i => s (φ i) - 1 / 16) χ
    (fun i => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i)))) u →
  LinearCoordinatesConvergeGen (fun i => X (φ i)) n (n - 2) (fun i => s (φ i)) χ
    (fun i => splittingLinearAction (B (φ i))
      (poleShiftedCoordinates (y (φ i)) (s (φ i)) (p (φ i)))) u

/-! ## Rotations of `ℝⁿ` -/

/-- An orthonormal family `u : Fin (n - 2) → ℝⁿ` is the image of the last `n - 2` coordinate
vectors under a linear isometry. -/
theorem exists_rotation_lastGen {n : ℕ} (u : Fin (n - 2) → EuclideanSpace ℝ (Fin n))
    (hu : Orthonormal ℝ u) :
    ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ j : Fin (n - 2), R (EuclideanSpace.single ⟨j.1 + 2, by omega⟩ 1) = u j := by
  classical
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k =>
    if h : 2 ≤ k.1 then u ⟨k.1 - 2, by omega⟩ else 0
  let s : Set (Fin n) := {k | 2 ≤ k.1}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : 2 ≤ i.1 := hi
    have hj' : 2 ≤ j.1 := hj
    simp only [Set.domRestrict_apply, v, hi', hj', ↓reduceDIte]
    rw [orthonormal_iff_ite.1 hu]
    have hiff : ((⟨i.1 - 2, by omega⟩ : Fin (n - 2)) = ⟨j.1 - 2, by omega⟩) ↔
        ((⟨i, hi⟩ : s) = ⟨j, hj⟩) := by
      rw [Subtype.mk.injEq, Fin.mk.injEq, Fin.ext_iff]
      omega
    simp only [hiff]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr.symm, fun j => ?_⟩
  have hj : (⟨j.1 + 2, by omega⟩ : Fin n) ∈ s := show 2 ≤ j.1 + 2 by omega
  rw [b.repr_symm_single, hb _ hj]
  simp [v]

section TransportGen
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
  (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- A chart from `ℝⁿ` is differentiable at points of its domain. -/
theorem CentredChartsRegularGen.mdifferentiableAt (hreg : CentredChartsRegularGen X n p U χ)
    {i : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U i) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) x :=
  ((hreg.2.2 i).1.contMDiffAt ((hreg.1 i).1.mem_nhds hx)).mdifferentiableAt (by simp)

/-- Rotated charts from `ℝⁿ` are centred charts. -/
theorem CentredChartsRegularGen.rotate (hreg : CentredChartsRegularGen X n p U χ) :
    CentredChartsRegularGen X n p (fun i => R ⁻¹' U i) (fun i v => χ i (R v)) := by
  refine ⟨fun i => ⟨(hreg.1 i).1.preimage R.continuous, ?_, ?_⟩, fun K hK => ?_,
    fun i => ⟨?_, ?_, ?_⟩⟩
  · change R 0 ∈ U i
    rw [map_zero]
    exact (hreg.1 i).2.1
  · change χ i (R 0) = p i
    rw [map_zero]
    exact (hreg.1 i).2.2
  · filter_upwards [hreg.2.1 _ (hK.image R.continuous)] with i hi x hx
    exact hi (mem_image_of_mem _ hx)
  · exact (hreg.2.2 i).1.comp R.contDiff.contMDiff.contMDiffOn fun v hv => hv
  · intro v hv v' hv' h
    exact R.injective ((hreg.2.2 i).2.1 hv hv' h)
  · have : (fun v => χ i (R v)) '' (R ⁻¹' U i) = χ i '' U i := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨R.symm v, ?_, ?_⟩
        · change R (R.symm v) ∈ U i
          rwa [R.apply_symm_apply]
        · change χ i (R (R.symm v)) = χ i v
          rw [R.apply_symm_apply]
    rw [this]
    exact (hreg.2.2 i).2.2

/-- Slice convergence gives the coefficient convergence of the rotated charts from `ℝⁿ`. -/
theorem euclideanChartsConverge_rotateGen (hreg : CentredChartsRegularGen X n p U χ)
    (h : FlatSliceConvergesGen X n S χ) :
    EuclideanChartsConverge X n S p (fun i => R ⁻¹' U i) (fun i v => χ i (R v)) := by
  obtain ⟨h1, h2, h3⟩ := hreg.rotate R
  refine ⟨h1, h2, h3, fun K hK m ε hε => ?_⟩
  have hK' : IsCompact (R '' K) := hK.image R.continuous
  filter_upwards [h _ hK' m ε hε, hreg.2.1 _ hK'] with i hi hKU x hx a b
  have hxU : R x ∈ U i := hKU (mem_image_of_mem _ hx)
  have hev : (fun z => ((X i).data.S.base.metric (S i)).inner (χ i (R z))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun v => χ i (R v)) z
          (EuclideanSpace.single a 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (fun v => χ i (R v)) z
          (EuclideanSpace.single b 1)) - if a = b then 1 else 0) =ᶠ[𝓝 x]
      (fun z => ((X i).data.S.base.metric (S i)).inner (χ i z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) z
          (R (EuclideanSpace.single a 1)))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) (χ i) z
          (R (EuclideanSpace.single b 1))) -
          inner ℝ (R (EuclideanSpace.single a 1)) (R (EuclideanSpace.single b 1))) ∘ R := by
    filter_upwards [((hreg.1 i).1.preimage R.continuous).mem_nhds hxU] with v hv
    have hd := hreg.mdifferentiableAt hv
    simp only [Function.comp_apply]
    rw [mfderiv_comp_isometry_apply _ R _ hd, mfderiv_comp_isometry_apply _ R _ hd,
      LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp
  refine le_of_eq_of_le (congrArg norm (hev.iteratedFDeriv ℝ m).eq_of_nhds) ?_
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hi (R x) (mem_image_of_mem _ hx) _ _ (by simp) (by simp)

/-- Linear coordinate convergence to `⟪u j, ·⟫` gives the split coordinates of the charts
rotated by `R` with `R e_{j+2} = u j`. -/
theorem splitCoordinatesConverge_rotateGen {Y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ}
    {u : Fin (n - 2) → EuclideanSpace ℝ (Fin n)}
    (hR : ∀ j : Fin (n - 2), R (EuclideanSpace.single ⟨j.1 + 2, by omega⟩ 1) = u j)
    (h : LinearCoordinatesConvergeGen X n (n - 2) S χ Y u) :
    SplitCoordinatesConverge X n S (fun i v => χ i (R v)) Y := by
  intro K hK m ε hε
  filter_upwards [h _ (hK.image R.continuous) m ε hε] with i hi x hx j
  have e : (fun v => Y i j (S i) (χ i (R v)) - v ⟨j.1 + 2, by omega⟩) =
      (fun v => Y i j (S i) (χ i v) - inner ℝ (u j) v) ∘ R := by
    funext v
    simp only [Function.comp_apply]
    rw [← hR j, LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  rw [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hi (R x) (mem_image_of_mem _ hx) j

end TransportGen

/-! ## Rotating the joint window -/

/-- The rotation of the joint variables `(σ, z, v, w)` of `ℝ × ℝⁿ × ℝⁿ × ℝⁿ`. -/
def jointRotationGen {n : ℕ} (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    where
  toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr
    (R.toLinearEquiv.prodCongr (R.toLinearEquiv.prodCongr R.toLinearEquiv))
  norm_map' q := by simp [Prod.norm_def]

@[simp] theorem jointRotationGen_apply {n : ℕ}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    jointRotationGen R q = (q.1, R q.2.1, R q.2.2.1, R q.2.2.2) := rfl

omit [FiniteDimensional ℝ E] in
/-- The coordinate expression in the identity chart of `ℝⁿ`. -/
theorem rowMetricCoord_refl_applyGen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : ℝ) (φ : EuclideanSpace ℝ (Fin n) → M)
    (q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    rowMetricCoord g t φ (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) q =
      (g (t + q.1)).inner (φ q.2.1)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ q.2.1 q.2.2.1)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) φ q.2.1 q.2.2.2) := rfl

/-- Joint window convergence survives the rotation of the charts from `ℝⁿ`. -/
theorem FlatWindowConvergesGen.rotate {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {S : ℕ → ℝ} {p : ∀ i, (X i).data.M} {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hreg : CentredChartsRegularGen X n p U χ) {a b : ℝ}
    (h : FlatWindowConvergesGen X n S χ a b) :
    FlatWindowConvergesGen X n S (fun i v => χ i (R v)) a b := by
  intro K hK q ε hε
  have hK' : IsCompact (R '' K) := hK.image R.continuous
  obtain ⟨k0, hk0⟩ := h (R '' K) hK' q ε hε
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hreg.2.1 _ hK')
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  have hxU : R x.2.1 ∈ U k := hk1 k (le_of_max_le_right hk) (mem_image_of_mem _ hx2)
  have hev : (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X k).data.S.base.metric (S k) (fun v => χ k (R v))
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) q -
          inner ℝ q.2.2.1 q.2.2.2) =ᶠ[𝓝 x]
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n) =>
        rowMetricCoord (X k).data.S.base.metric (S k) (χ k)
          (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) q -
          inner ℝ q.2.2.1 q.2.2.2) ∘ jointRotationGen R := by
    have hopen : IsOpen ((fun q : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => R q.2.1) ⁻¹' U k) :=
      (hreg.1 k).1.preimage (R.continuous.comp (continuous_fst.comp continuous_snd))
    filter_upwards [hopen.mem_nhds hxU] with q hq
    have hd := hreg.mdifferentiableAt hq
    simp only [Function.comp_apply, rowMetricCoord_refl_applyGen, jointRotationGen_apply]
    rw [mfderiv_comp_isometry_apply _ R _ hd, mfderiv_comp_isometry_apply _ R _ hd,
      LinearIsometryEquiv.inner_map_map]
    rfl
  refine le_of_eq_of_le (congrArg norm (hev.iteratedFDeriv ℝ r).eq_of_nhds) ?_
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  refine hk0 k (le_of_max_le_left hk) r hr _ ⟨hx1, mem_image_of_mem _ hx2, ?_, ?_⟩
  · simpa [mem_closedBall_zero_iff] using hx3
  · simpa [mem_closedBall_zero_iff] using hx4

/-! ## The assemblies -/

/-- **`CentredFlatCoreStatementGen` (job J30) over the three children** (step 5 of the paper
route, dimension `n`). The past charts of child A extend to the two-sided window by child B;
child C moves the coordinate limit to the centre slice; a rotation `R` with `R e_{j+2} = u j`
makes the limit coordinates the last `n - 2` projections. The slices are `0` and `-τ`,
`τ = 1/16`, and the past window is `[-1/8, 0]`. Port of `centredFlatCore_of_children`. -/
theorem centredFlatCoreGen_of_children {n : ℕ}
    (hA : CentredPastFlatChartsStatementGen.{u} E n)
    (hB : ForwardFlatChartsStatementGen.{u} E n)
    (hC : CentredForwardCoordinatesStatementGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredFlatCoreStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows
  obtain ⟨φ, hφ, U, χ, u, hu, hreg, hpast, hcoord⟩ := hA hdim hn hWA A X y s p B δ D hrows
  obtain ⟨hwin, hslice⟩ := hB hdim hn (fun i => X (φ i)) (fun i => s (φ i))
    (fun i => p (φ i)) U χ
    (fun i => centred_window_subset_three (hrows.tol_pos (φ i)) (hrows.tol_le (φ i))
      (hrows.regular (φ i))) hreg hpast
  have hcoordT := hC hdim hn hWA A X y s p B δ D hrows φ hφ U χ u hu hreg hwin hcoord
  obtain ⟨R, hR⟩ := exists_rotation_lastGen u hu
  have hs0 : FlatSliceConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ := by
    have h0 := hslice 0 ⟨by norm_num, by norm_num⟩
    simp only [add_zero] at h0
    exact h0
  have hsτ : FlatSliceConvergesGen (fun i => X (φ i)) n (fun i => s (φ i) - 1 / 16) χ := by
    have h0 := hslice (-(1 / 16)) ⟨by norm_num, by norm_num⟩
    simp only [← sub_eq_add_neg] at h0
    exact h0
  have hwinR := hwin.rotate R hreg
  refine ⟨φ, hφ, fun i => R ⁻¹' U i, fun i v => χ i (R v),
    euclideanChartsConverge_rotateGen R hreg hs0,
    ⟨1 / 16, by norm_num, by norm_num, euclideanChartsConverge_rotateGen R hreg hsτ⟩,
    splitCoordinatesConverge_rotateGen R hR hcoordT, fun K hK => ⟨1 / 8, by norm_num, fun q => ?_⟩⟩
  exact (hwinR K hK q).mono_set
    (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl)

/-- The unit-scale charts (J31's child) are clauses (a), (b) of the Gen flat core (J30). -/
theorem centredFlatCoreChartsGen_of_coreGen {n : ℕ}
    (hCore : CentredFlatCoreStatementGen.{u} E n) :
    CentredFlatCoreChartsStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows
  obtain ⟨φ, hφ, U, ψ, ha, -, hb, -⟩ := hCore hdim hn hWA A X y s p B δ D hrows
  exact ⟨φ, hφ, U, ψ, ha, hb⟩

/-- **`CentredFlatCoreChartsStatementGen` over its three children** (the J31 target): the
projection of `centredFlatCoreGen_of_children`. -/
theorem centredFlatCoreChartsGen_of_children {n : ℕ}
    (hA : CentredPastFlatChartsStatementGen.{u} E n)
    (hB : ForwardFlatChartsStatementGen.{u} E n)
    (hC : CentredForwardCoordinatesStatementGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredFlatCoreChartsStatementGen.{u} E n :=
  centredFlatCoreChartsGen_of_coreGen (centredFlatCoreGen_of_children hA hB hC)

/-- **`CentredFlatCoreStatementGen` over the two open children** A and C: child B is
`forwardFlatChartsGen` (proved for every `n`). -/
theorem centredFlatCoreGen_of_openChildren {n : ℕ}
    (hA : CentredPastFlatChartsStatementGen.{u} E n)
    (hC : CentredForwardCoordinatesStatementGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredFlatCoreStatementGen.{u} E n :=
  centredFlatCoreGen_of_children hA (forwardFlatChartsGen n) hC

/-- **`CentredFlatCoreChartsStatementGen` over the two open children** A and C. -/
theorem centredFlatCoreChartsGen_of_openChildren {n : ℕ}
    (hA : CentredPastFlatChartsStatementGen.{u} E n)
    (hC : CentredForwardCoordinatesStatementGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredFlatCoreChartsStatementGen.{u} E n :=
  centredFlatCoreChartsGen_of_children hA (forwardFlatChartsGen n) hC

end RicciFlow.Bamler.Structure
