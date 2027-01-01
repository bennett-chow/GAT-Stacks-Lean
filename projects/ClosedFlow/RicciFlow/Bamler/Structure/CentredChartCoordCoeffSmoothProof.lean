/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyCoordPDEProof
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionPiece

/-! # Child (a2-iii-2): the chart coefficients are smooth where `det G ≠ 0`, proved

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`.

`centredChartCoordCoeffSmooth` proves `CentredChartCoordCoeffSmoothStatement E`
(`CentredChartFamilyCoordPDEProof.lean`). At a point `x₀ = (x₁, s)` of `ch.target × (a, b)` with
chart point in `U_i`, the read `Ψᵢ = lrstRead (Dg.map i) _ c ch` is smooth near `(s, x₁)`
(`Dg.joint_smooth` on the open `lrstChartRegion₀`), and `Tᵢ + s` lies in the regular slab of
the row (`s > -1 > -1/εᵢ`). So the metric entries `Gᵢ` are smooth near `x₀`
(`contDiffAt_pullbackMetricCoefficients_partial`) and so is the mixed time coefficient `τ`
(`ccps_contDiffAt_timeCoefficients`, the same argument with the time partial
`ccps_contMDiffAt_partial_fst`). Then `G⁻¹` is smooth at the invertible `Gᵢ(x₀)`
(`ccps_contDiffAt_inv`), `∂G` is smooth as the derivative of a smooth map, and `ccpA`, `ccpB`
are sums of products of these.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic smoothness lemmas -/

open scoped Matrix.Norms.Elementwise in
/-- **Smoothness of the inverse matrix at an invertible point**, from smoothness of the entries
at that point (`A⁻¹ = det⁻¹ • adj A`). -/
theorem ccps_contDiffAt_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (N : X → Matrix (Fin n) (Fin n) ℝ) {x₀ : X}
    (hN : ∀ a b : Fin n, ContDiffAt ℝ ∞ (fun x => N x a b) x₀) (hx₀ : (N x₀).det ≠ 0)
    (k l : Fin n) : ContDiffAt ℝ ∞ (fun x => (N x)⁻¹ k l) x₀ := by
  classical
  have hdetN : ∀ N' : X → Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, ContDiffAt ℝ ∞ (fun x => N' x a b) x₀) →
      ContDiffAt ℝ ∞ (fun x => (N' x).det) x₀ := fun N' h =>
    (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).contDiffAt.comp x₀
      (contDiffAt_pi.2 fun a => contDiffAt_pi.2 (h a))
  have hadj : ContDiffAt ℝ ∞ (fun x => (N x).adjugate k l) x₀ := by
    simp_rw [Matrix.adjugate_apply]
    refine hdetN (fun x => (N x).updateRow l (Pi.single k 1)) fun a b => ?_
    rcases eq_or_ne a l with h | h
    · subst h
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne h]
      exact hN a b
  have hcongr : (fun x => (N x)⁻¹ k l) = fun x => ((N x).det)⁻¹ * (N x).adjugate k l := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  exact ((hdetN N hN).inv hx₀).mul hadj

section Joint

variable {V E' M' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']

omit [FiniteDimensional ℝ E'] in
/-- **The time differential of a jointly smooth map is a smooth section.** For
`F : ℝ × V → M` smooth at `p₀`, `p ↦ (F p, ∂_σ F(·, p.2)(p.1))` is smooth at `p₀` as a section
of `Hom(ℝ, TM)` along `F`. -/
theorem ccps_contMDiffAt_partial_fst {F : ℝ × V → M'} {p₀ : ℝ × V}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E') ∞ F p₀) :
    ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, E').prod 𝓘(ℝ, ℝ →L[ℝ] E')) ∞
      (fun p => (⟨F p, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun σ => F (σ, p.2)) p.1⟩ :
        TotalSpace (ℝ →L[ℝ] E')
          (fun m => Bundle.Trivial M' ℝ m →L[ℝ] TangentSpace 𝓘(ℝ, E') m))) p₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hF, ?_⟩
  have hpr : ContMDiffAt (𝓘(ℝ, ℝ × V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × V) ∞
      (fun x : (ℝ × V) × ℝ => (x.2, x.1.2)) (p₀, p₀.1) :=
    contMDiffAt_snd.prodMk_space ((contDiff_snd.contMDiff.contMDiffAt).comp _ contMDiffAt_fst)
  have hu : ContMDiffAt (𝓘(ℝ, ℝ × V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E') ∞
      (Function.uncurry fun (p : ℝ × V) (σ : ℝ) => F (σ, p.2)) (p₀, p₀.1) :=
    hF.comp (p₀, p₀.1) hpr
  have hd := ContMDiffAt.mfderiv (fun (p : ℝ × V) (σ : ℝ) => F (σ, p.2)) (fun p => p.1) hu
    contDiff_fst.contMDiff.contMDiffAt (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with y
  ext
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def]
  rfl

/-- **Joint smoothness of the mixed time coefficients along a jointly smooth map.** For a
smooth metric family `g`, an open set `T` of regular times and `F : ℝ × V → M` smooth at `p₀`
with `τ + p₀.1 ∈ T`, `(σ, z) ↦ g(τ + σ)(∂_σ F ·, d_z F ·)(F(σ, z))` is smooth at `p₀`. -/
theorem ccps_contDiffAt_timeCoefficients {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E') M'} (hG : MetricFamilySmoothOn D g)
    {T : Set ℝ} (hT : IsOpen T) (hTD : T ⊆ D.regular) (τ : ℝ)
    {F : ℝ × V → M'} {p₀ : ℝ × V} (hF : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E') ∞ F p₀)
    (hp₀ : τ + p₀.1 ∈ T) :
    ContDiffAt ℝ ∞ (fun p : ℝ × V =>
      ((g (τ + p.1)).inner (F p)).bilinearComp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (fun σ => F (σ, p.2)) p.1)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') (fun z => F (p.1, z)) p.2)) p₀ := by
  have hD₁ := ccps_contMDiffAt_partial_fst hF
  have hD := contMDiffAt_partial_mfderiv hF
  have hsec := MetricFamilySmoothOn.metricCLMSection_contMDiffOn hG hTD
  have hsecAt := hsec.contMDiffAt ((hT.prod isOpen_univ).mem_nhds
    (⟨hp₀, mem_univ _⟩ : (τ + p₀.1, F p₀) ∈ T ×ˢ (univ : Set M')))
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × V => τ + q.1) p₀ :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffAt
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E')) ∞
      (fun q : ℝ × V => (τ + q.1, F q)) p₀ :=
    hτ.prodMk hF
  have hG' : ContMDiffAt 𝓘(ℝ, ℝ × V)
      (𝓘(ℝ, E').prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun q : ℝ × V => (⟨F q, (g (τ + q.1)).inner (F q)⟩ :
        TotalSpace (E' →L[ℝ] E' →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x →L[ℝ] ℝ))) p₀ :=
    hsecAt.comp p₀ hmap
  have hB := hG'.clm_bundle_bilinearComp
    (U₁ := TangentSpace 𝓘(ℝ, E')) (U₂ := TangentSpace 𝓘(ℝ, E')) (U₃ := Bundle.Trivial M' ℝ)
    (U₄ := Bundle.Trivial M' ℝ) (U₅ := Bundle.Trivial M' V) hD₁ hD
  have h := (contMDiffAt_totalSpace.mp hB).2
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [] with y
  ext v
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]

end Joint

/-! ## The chart coefficients -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Coeff

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ}
  {hI : ∀ o, (limitRowWindow Z φ R M (-1) o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M (-1) o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M (-1))}

/-- **The read is smooth and the row time regular at a good chart point.** For `x₀` in
`ch.target × (a, b)` with chart point in `U_i`, the read `Ψᵢ` is smooth at `(s, x₁)` and
`Tᵢ + s` lies in the regular slab of the row. -/
theorem ccps_read_setup (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo (-1) 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ Dg.domain i) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
        (lrstRead (Dg.map i) (Z (φ i)).p c ch) (x₀.2, x₀.1) ∧
      (Z (φ i)).T + x₀.2 ∈ Ioo (splittingStart (Z (φ i)).T (Z (φ i)).tolerance 1) (Z (φ i)).T := by
  have hIcc : x₀.2 ∈ Icc a b := Ioo_subset_Icc_self hx₀.2
  have hint : x₀.2 ∈ interior c.times := hsub hIcc
  have hreg : ((x₀.2, x₀.1) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      lrstChartRegion₀ c ch (Dg.domain i) := by
    refine ⟨hint, hx₀.1, fun h => ?_⟩
    have he : stChartWindowTime c hab hsub x₀.2 = ⟨x₀.2, h⟩ :=
      Subtype.ext (stChartWindowTime_coe_of_mem c hab hsub hIcc)
    rw [show stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) =
      c.toSpaceTime (ch.symm x₀.1, ⟨x₀.2, h⟩) from
        congrArg (fun t => c.toSpaceTime (ch.symm x₀.1, t)) he] at hD
    exact hD
  have hO : IsOpen (lrstChartRegion₀ c ch (Dg.domain i)) :=
    isOpen_lrstChartRegion₀ c ch (Dg.domain_open i)
  refine ⟨(Dg.joint_smooth c i ch hch).contMDiffAt (hO.mem_nhds hreg), ?_⟩
  have hσ : x₀.2 ∈ Ioo (-1 : ℝ) 0 := hwin hIcc
  have htol := (Z (φ i)).tolerance_mem
  have hinv : 1 < (Z (φ i)).tolerance⁻¹ := (one_lt_inv₀ htol.1).2 htol.2
  simp only [splittingStart, one_pow, mul_one, mem_Ioo]
  constructor <;> linarith [hσ.1, hσ.2]

/-- **The metric entries are smooth at a good chart point.** -/
theorem ccps_metric_contDiffAt
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo (-1) 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ Dg.domain i) (k l : Fin c.dim) :
    ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ Dg.map c ch i x k l) x₀ := by
  obtain ⟨hF, htime⟩ := ccps_read_setup Dg c hab hsub hwin hch i hx₀ hD
  have hint : x₀.2 ∈ interior c.times := hsub (Ioo_subset_Icc_self hx₀.2)
  have hB := contDiffAt_pullbackMetricCoefficients_partial
    (Z (φ i)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ i)).regularSlab (Z (φ i)).T hF htime
  have hcomp := ((hB.comp x₀ (contDiff_snd.prodMk contDiff_fst).contDiffAt).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single k (1 : ℝ)))).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single l (1 : ℝ)))
  refine hcomp.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y : EuclideanSpace ℝ (Fin c.dim) × ℝ in 𝓝 x₀, y.2 ∈ interior c.times :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  filter_upwards [hev] with y hy
  have hy' : y.2 ∈ c.times := interior_subset hy
  simp only [ccpMetric, Matrix.of_apply, lrstRowMetricCoord, hy', ↓reduceDIte,
    Function.comp_apply, pullbackMetricCoefficients_apply, lrstRead_slice_eq _ _ c ch hy']
  rfl

/-- **The time coefficients are smooth at a good chart point.** -/
theorem ccps_time_contDiffAt
    (Dg : LimitRowSpacetimeMapsAlong'' Z φ R C M (-1) hI hIn hcompat id)
    (c : R.flow.RegularChart) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ interior c.times)
    (hwin : Icc a b ⊆ Ioo (-1) 0)
    {ch : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hch : ch ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (i : ℕ)
    {x₀ : EuclideanSpace ℝ (Fin c.dim) × ℝ} (hx₀ : x₀ ∈ ch.target ×ˢ Ioo a b)
    (hD : stChartWindowPoint c hab hsub (ch.symm x₀.1, x₀.2) ∈ Dg.domain i) (m : Fin c.dim) :
    ContDiffAt ℝ ∞ (fun x => ccpTime Z φ Dg.map c ch i x m) x₀ := by
  obtain ⟨hF, htime⟩ := ccps_read_setup Dg c hab hsub hwin hch i hx₀ hD
  have hB := ccps_contDiffAt_timeCoefficients
    (Z (φ i)).isSolutionOn.smoothMetric isOpen_Ioo (Z (φ i)).regularSlab (Z (φ i)).T hF htime
  exact ((hB.comp x₀ (contDiff_snd.prodMk contDiff_fst).contDiffAt).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))).clm_apply
    (contDiffAt_const (c := EuclideanSpace.single m (1 : ℝ)))

end Coeff

/-- **Child (a2-iii-2), proved.** See the module docstring. -/
theorem centredChartCoordCoeffSmooth : CentredChartCoordCoeffSmoothStatement.{u} E := by
  intro _ Y Z htol φ R C hlim M hS hI hIn hcompat Dg c a b hab hsub hwin ch hch i x hx hD hdet
  have hG : ∀ k l, ContDiffAt ℝ ∞ (fun x => ccpMetric Z φ Dg.map c ch i x k l) x :=
    ccps_metric_contDiffAt Dg c hab hsub hwin hch i hx hD
  have hA : ∀ k l, ContDiffAt ℝ ∞ (ccpA Z φ Dg.map c ch i k l) x := fun k l =>
    ccps_contDiffAt_inv (fun x => ccpMetric Z φ Dg.map c ch i x) hG hdet k l
  have hdG : ∀ l a' b', ContDiffAt ℝ ∞ (fun x => ccpMetricDeriv Z φ Dg.map c ch i x l a' b') x :=
    fun l a' b' => ((hG a' b').fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := ((EuclideanSpace.single l (1 : ℝ), (0 : ℝ)) :
        EuclideanSpace ℝ (Fin c.dim) × ℝ)))
  have hΓ : ∀ k a' b', ContDiffAt ℝ ∞
      (fun x => ccpChristoffel Z φ Dg.map c ch i x k a' b') x := by
    intro k a' b'
    simp only [ccpChristoffel]
    refine ContDiffAt.sum fun m _ => ?_
    exact (hA k m).mul ((((hdG a' b' m).add (hdG b' a' m)).sub (hdG m a' b')).div_const 2)
  have hτ : ∀ m, ContDiffAt ℝ ∞ (fun x => ccpTime Z φ Dg.map c ch i x m) x :=
    ccps_time_contDiffAt Dg c hab hsub hwin hch i hx hD
  refine ⟨hA, fun k => ?_⟩
  change ContDiffAt ℝ ∞ (fun x => ccpB Z φ Dg.map c ch i k x) x
  simp only [ccpB]
  refine ((ContDiffAt.sum fun a' _ => ContDiffAt.sum fun b' _ => ?_).neg).add
    (ContDiffAt.sum fun m _ => (hA k m).mul (hτ m))
  exact (hA a' b').mul (hΓ k a' b')

end RicciFlow.Bamler.Structure
