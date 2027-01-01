/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenGluePotentialChartProof
import RicciFlow.Analysis.Calculus.Compactness.SliceLimitHelpers
import RicciFlow.Analysis.Calculus.SliceTimeShift

/-! # The potential time-variation child over uniform slice bounds of the row kernels

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561.

`rowSliceGluePotentialTimeVariationGen_of_kernelSliceBounds` proves the child
`RowSliceGluePotentialTimeVariationStatementGen E n k Δ`
(`RowSliceGenGluePotentialChartProof.lean`) over one new child,
`RowSliceGlueKernelSliceBoundsStatementGen E n k Δ`: for a compact `K ⊆ c'.target` there is
`η > 0` such that the coordinate expressions
`H_i(σ, z) = K_i(p_i, 0; F_i z, -a + σ)`, `F_i = ψ_i(φ(c'⁻¹ ·, -a))`, have joint `C^p` norms on
`[-η, η] × K` bounded uniformly in `i` (eventually), for every `p`.

*Proved here.* With `σ_i = t_i + a → 0`, the quantity to estimate is
`H_i(σ_i, ·) - H_i(0, ·)`. The `H_i` are eventually smooth on an open set containing
`[-η', η'] × K` (`slice_smooth`, `exhausts`, joint smoothness of the kernel before the pole,
`KernelSmoothOn.contMDiffOn_earlier`). By the mean value theorem in `σ`
(`norm_iteratedFDeriv_slice_sub_le`, `RicciFlow/Analysis/Calculus/SliceTimeShift.lean`),
`‖D^r_z (H_i(σ_i, ·) - H_i(0, ·))‖ ≤ B_{p+1} |σ_i| → 0` on `K` for `r ≤ p`.

Note: the Ricci decay of the rows does not enter. The time derivative of the kernel is
`∂_s K_i = -Δ K_i + R K_i`, whose Laplacian term does not decay (the limit density is not
static); the variation is small because `|t_i + a| → 0`, not because `∂_s K_i → 0`.

## The child

`RowSliceGlueKernelSliceBoundsStatementGen` has the binders of
`RowSliceGlueRicciDecayStatementGen` (no sequence of times `t`). Paper argument (Bamler II §9,
Theorem 9.31 proof): on a compact neighbourhood `N ⊆ ℛ*` of `φ(c'⁻¹ K, -a)` over the times
`[-a - η, -a + η]`, the curvature radius has a uniform floor (`radius_lower`), so `|∇^m Rm|`
is bounded on the `ψ_i`-images by Shi's estimates; the kernels are bounded above there
(`density_tendsto`: `K_i ∘ ψ_i → v^∞` locally uniformly). Interior parabolic estimates for
`□* K_i = 0` then bound `|∂_s^j ∇^m K_i|` near `F_i(K)` at the times `-a + σ`. The maps `F_i`
are local isometries from `(·, F_i^* g_i(-a))` with `F_i^* g_i(-a) → g^∞_{-a}` in `C^∞`
(`slice_metric`), so the Christoffel symbols of `F_i^* g_i(-a)` are bounded in every `C^p` on
`K`, and the coordinate derivatives of `K_i(F_i ·, -a + σ)` are polynomial in these bounded
quantities (`g_i(-a + σ)`-covariant derivatives differ from `g_i(-a)` ones by integrals of
`∇ Ric`, also bounded).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child (uniform slice bounds of the row kernels).** In the situation of
`RowSliceGluePotentialTimeVariationStatementGen` (without the times `t`), for every compact
`K ⊆ c'.target` there is `η > 0` such that, for every `p`, the coordinate expressions
`H_i(σ, z) = K_i(p_i, 0; F_i z, -a + σ)` along the slice `F_i = ψ_i(φ(c'⁻¹ ·, -a))` of the
glued maps eventually have all iterated derivatives of order `≤ p` bounded by one constant on
`[-η, η] × K`.

Why it is true: see the module docstring (curvature radius floor and Shi's estimates, local
upper bound of the kernels from `density_tendsto`, interior parabolic estimates for
`□* K_i = 0`, and the `C^∞` convergence `slice_metric` of `F_i^* g_i(-a)`). -/
def RowSliceGlueKernelSliceBoundsStatementGen (n k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = n, ∀ hn : 0 < n, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  ∀ htime : (∀ i, (X i).time = 0),
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 →
    R.flow.IsFutureContinuous →
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) →
    R.HasSingletonSlice 0 →
  ∀ C : MetricFlow.Correspondence.{u, u}
      (fun o => (rowSlabFamily X hrows.hasRegularKernelSlab φ R o).flow) (Iic (0 : ℝ)),
    (∀ s, CompleteSpace (C.Space s)) → (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) →
    ConvergesWithinOnCompacts (rowSlabFamily X hrows.hasRegularKernelSlab φ R) C ∅ →
  ∀ a : ℝ, a ∈ Icc (1 : ℝ) 2 →
  ∀ (b : ℝ) (M : ℕ), b < -a → (∀ j, (hrows.limitRow (φ (j + M))).shiftStart < b) →
    Setting (limitRowWindow hrows.limitRow φ R M b)
      (limitRowWindowCorrespondence hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b)
      (∅ ∩ Ioo b 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow hrows.limitRow φ R M b o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow hrows.limitRow φ R M b)),
  ∀ κ : ℕ → ℕ, StrictMono κ →
  ∀ D : LimitRowSpacetimeMapsAlong' hrows.limitRow φ R (hrows.pkbCorrespondence htime C)
    M b hI hIn hcompat κ,
  (∀ z : MetricFlow.SliceManifold R.flow (-a) n, sliceInclusionGen R.flow (-a) n z ∈
    limitRowStar hrows.limitRow φ R (hrows.pkbCorrespondence htime C) M b hI hIn hcompat) →
  ∀ (φc : R.flow.RegularChart) (ht : -a ∈ φc.openTimes), φc.dim = n →
  ∀ c' ∈ atlas (EuclideanSpace ℝ (Fin φc.dim)) φc.Carrier,
    ∀ K ⊆ c'.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, ∃ B : ℝ,
      ∀ᶠ i in atTop, ∀ q ∈ Icc (-η) η ×ˢ K, ∀ r ≤ p,
        ‖iteratedFDeriv ℝ r (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) =>
          (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
            (D.map i (φc.toSpaceTime (c'.symm q.2, ⟨-a, ht.1⟩))) (-a + q.1)) q‖ ≤ B

/-! ## The parent -/

/-- **The potential time-variation child over the uniform slice bounds of the kernels.** -/
theorem rowSliceGluePotentialTimeVariationGen_of_kernelSliceBounds {n k Δ : ℕ}
    (h : RowSliceGlueKernelSliceBoundsStatementGen.{u} E n k Δ) :
    RowSliceGluePotentialTimeVariationStatementGen.{u} E n k Δ := by
  intro hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C hCc hCs hconv t hage a
    ha hA b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hK hKc p
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨η, hη, hbd⟩ := h hdim hn0 hWA A X δ yr hrows htime hself φ hφ R hR hfc hRb hR0 C
    hCc hCs hconv a ha b M hb hlt hS hI hIn hcompat κ hκ D hmem φc ht hn c' hc' K hKc hK
  obtain ⟨B, hB⟩ := hbd (p + 1)
  set η' := min η (1 / 2) with hη'
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'1 : η' ≤ 1 / 2 := min_le_right _ _
  -- the times `σ_i = t_i + a → 0`
  have hφκ : Tendsto (fun i => φ (κ i)) atTop atTop := (hφ.comp hκ).tendsto_atTop
  have htT : Tendsto (fun i => t (φ (κ i))) atTop (𝓝 (-a)) := by
    refine ((hA.comp hφκ).neg).congr fun i => ?_
    simp [htime]
  have habs : Tendsto (fun i => |t (φ (κ i)) + a|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => t (φ (κ i)) + a) atTop (𝓝 0) := by
      simpa using htT.add_const a
    simpa using h1.abs
  have hev1 : ∀ᶠ i in atTop, |t (φ (κ i)) + a| ≤ η' := habs.eventually (ge_mem_nhds hη'pos)
  -- the slice points of `K` eventually lie in the domains of the glued maps
  have hcont : Continuous fun y : φc.Carrier => φc.toSpaceTime (y, ⟨-a, ht.1⟩) :=
    φc.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  set Kst := (fun z => φc.toSpaceTime (c'.symm z, ⟨-a, ht.1⟩)) '' K
  have hKst' : IsCompact Kst :=
    hK.image_of_continuousOn (hcont.comp_continuousOn (c'.continuousOn_symm.mono hKc))
  have hdom := D.exhausts Kst hKst' (by
    rintro _ ⟨z, _, rfl⟩
    exact hmem (φc.toSliceManifold ht hn (c'.symm z)))
  intro ε hε
  have hev2 : ∀ᶠ i in atTop, B * |t (φ (κ i)) + a| ≤ ε := by
    have h2 : Tendsto (fun i => B * |t (φ (κ i)) + a|) atTop (𝓝 0) := by
      simpa using habs.const_mul B
    exact h2.eventually (ge_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB.and (hdom.and (hev1.and hev2)))
  refine ⟨N, fun i hi r hr z hz => ?_⟩
  obtain ⟨hBi, hdi, h1i, h2i⟩ := hN i hi
  set H : ℝ × EuclideanSpace ℝ (Fin φc.dim) → ℝ := fun q =>
    (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
      (D.map i (φc.toSpaceTime (c'.symm q.2, ⟨-a, ht.1⟩))) (-a + q.1) with hH
  -- the open set of smoothness
  set O : Set φc.Carrier := {y | φc.toSpaceTime (y, ⟨-a, ht.1⟩) ∈ D.domain i} with hOdef
  have hO : IsOpen O := (D.domain_open i).preimage hcont
  have hVo : IsOpen (c'.target ∩ c'.symm ⁻¹' O) :=
    c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hO
  set U : Set (ℝ × EuclideanSpace ℝ (Fin φc.dim)) :=
    (Prod.fst ⁻¹' Ioo (a - 4) a) ∩ (Prod.snd ⁻¹' (c'.target ∩ c'.symm ⁻¹' O)) with hUdef
  have hUo : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter (hVo.preimage continuous_snd)
  have hsymm : ∀ y ∈ c'.target, ContMDiffAt (𝓡 φc.dim) (𝓡 φc.dim) ∞ c'.symm y := fun y hy =>
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_target.mem_nhds hy)
  have hHU : ContDiffOn ℝ ∞ H U := by
    intro q hq
    have hFat : ContMDiffAt (𝓡 φc.dim) 𝓘(ℝ, E) ∞
        (fun y => D.map i (φc.toSpaceTime (y, ⟨-a, ht.1⟩))) (c'.symm q.2) :=
      (D.slice_smooth φc i (-a) ht.1).contMDiffAt (hO.mem_nhds hq.2.2)
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) (𝓡 φc.dim) ∞ Prod.snd q :=
      contDiff_snd.contMDiff.contMDiffAt
    have hF := (hFat.comp _ (hsymm q.2 hq.2.1)).comp q hsnd
    have hT : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin φc.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin φc.dim) => -a + q.1) q :=
      (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt
    have hG := hT.prodMk hF
    have h4 := hrows.four_le_slab_length (φ (κ i))
    rw [htime] at h4
    have hker := ((X (φ (κ i))).isKernel.smooth.contMDiffOn_earlier le_rfl
      (X (φ (κ i))).data.basepoint).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (x := (-a + q.1,
        D.map i (φc.toSpaceTime (c'.symm q.2, ⟨-a, ht.1⟩))))
        ⟨⟨by linarith [hq.1.1], by rw [htime]; linarith [hq.1.2]⟩, trivial⟩)
    exact (contMDiffAt_iff_contDiffAt.1 (hker.comp q hG)).contDiffWithinAt
  -- the segment
  have hτ : ∀ τ ∈ uIcc 0 (t (φ (κ i)) + a), -η' ≤ τ ∧ τ ≤ η' := by
    intro τ hτ
    obtain ⟨hl, hu⟩ := abs_le.1 h1i
    rcases mem_uIcc.1 hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have hseg : ∀ τ ∈ uIcc 0 (t (φ (κ i)) + a), (τ, z) ∈ U := by
    intro τ hτ'
    obtain ⟨hl, hu⟩ := hτ τ hτ'
    refine ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, hKc hz, ?_⟩
    exact hdi ⟨z, hz, rfl⟩
  have hbound : ∀ τ ∈ uIcc 0 (t (φ (κ i)) + a),
      ‖iteratedFDeriv ℝ (r + 1) H (τ, z)‖ ≤ B := by
    intro τ hτ'
    obtain ⟨hl, hu⟩ := hτ τ hτ'
    exact hBi (τ, z) ⟨⟨by linarith, by linarith⟩, hz⟩ (r + 1) (by omega)
  have hmain := norm_iteratedFDeriv_slice_sub_le hUo hHU r hseg hbound
  have hfun : (fun y => H (t (φ (κ i)) + a, y) - H ((0 : ℝ), y)) =
      fun y => (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (t (φ (κ i))) -
        (X (φ (κ i))).kernel (X (φ (κ i))).data.basepoint (X (φ (κ i))).time
          (D.map i (φc.toSpaceTime (c'.symm y, ⟨-a, ht.1⟩))) (-a) - 0 := by
    funext y
    simp only [hH, sub_zero]
    rw [show -a + (t (φ (κ i)) + a) = t (φ (κ i)) by ring, add_zero]
  simp only [mapDerivNorm]
  rw [← hfun]
  exact hmain.trans h2i

end RicciFlow.Bamler.Structure
