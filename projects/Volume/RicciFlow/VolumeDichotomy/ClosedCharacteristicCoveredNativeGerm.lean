/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential
import RicciFlow.VolumeDichotomy.ClosedCharacteristicNativeSmoothCurves
import RicciFlow.VolumeDichotomy.ClosedPhysicalCharacteristicFlowOnNativeChart

/-! # Native coordinate germs of the actual covered maximal characteristic -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- An actual covered maximal characteristic has a native negative-gradient
coordinate germ at its initial point, with the original physical clock.
The coordinate curve and its smooth suspension are constructed here. -/
theorem covered_maximal_characteristic_exists_native_germ {I : Set ℝ}
    (R : MetricFlowPair.{u} I) (ord : R.times.OrdConnected)
    (past : R.times ⊆ Iio (0 : ℝ)) {H : ℝ≥0} (conc : R.flow.IsHConcentrated H)
    (A : Set R.flow.RegularChart) (n : ℕ) (W : ℝ) :
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let F := coveredDistinguishedPotential R ord A n W
    ∀ (Z : (p : X) → TangentSpace J p)
      (_ : ContMDiff J J.tangent ∞ (fun p => (⟨p,Z p⟩ : TangentBundle J X)))
      (_ : ∀ (φ : R.flow.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
        (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
        let e := φ.toCoveredRegularSpacetime hφ hn
        Z (e p) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J e p
          (1,-gradientFun (φ.metric (p.1 : ℝ)) (fun y => F (e (p.1,y))) p.2))
      (z : X),
      ∃ (φ : R.flow.RegularChart) (_ : φ ∈ A) (V : Opens φ.Carrier) (γ : ℝ → V)
        (_ : CoveredSpacetime.clock z ∈ interior φ.times),
        let f (q : ℝ) (y : V) := -Real.log
          (pullFun φ id (nonterminalDensity ord R.conjugate) (q,y.val)) -
          (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
        (∀ᶠ q in 𝓝 (CoveredSpacetime.clock z), HasMFDerivAt 𝓘(ℝ) (𝓡 φ.dim) γ q
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-gradientFun ((φ.metric q).restrictOpen V) (f q) (γ q)))) ∧
        (∀ᶠ q in 𝓝 (CoveredSpacetime.clock z), ∃ hq : q ∈ interior φ.times,
          (CoveredRegularSpacetime.nativePoint
            (maximalIntegralCurve Z z (q-CoveredSpacetime.clock z))).val =
            φ.toSpaceTime ((γ q).val, ⟨q,interior_subset hq⟩)) := by
  intro X J F Z sZ field z
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  obtain ⟨φ,hφ,hn,p,rfl⟩ := CoveredRegularSpacetime.exists_eq_toCoveredRegularSpacetime z
  let χ := φ.toCoveredRegularSpacetime hφ hn
  let T := φ.toRegularPartChart.interiorTimeDomain
  obtain ⟨l,u,slab,wide⟩ := mem_nhds_iff_exists_Ioo_subset.mp (T.isOpen.mem_nhds p.1.property)
  obtain ⟨a,la,as'⟩ := exists_between slab.1
  obtain ⟨b,sb,bu⟩ := exists_between slab.2
  have ab : a ≤ b := (as'.trans sb).le
  have band : Ioo l u ⊆ interior φ.times :=
    wide.trans (interior_mono (fun _ h => h.1))
  let V : Opens φ.Carrier := ⊤
  let x : V := ⟨p.2,mem_univ _⟩
  let f (q : ℝ) (y : φ.Carrier) := -Real.log
    (pullFun φ id (nonterminalDensity ord R.conjugate) (q,y)) -
    (n : ℝ)/2 * Real.log (4*Real.pi*(0-q)) - W
  have actual (q : T) (y : φ.Carrier) : F (χ (q,y)) = f q y := by
    have adm : (q : ℝ) ∈ φ.times := (interior_subset q.property).1
    change _ = -Real.log (pullFun φ id (nonterminalDensity ord R.conjugate) (q,y)) - _ - W
    rw [SmoothConvergence.pullFun,dite_eq_left adm]
    rfl
  have compat : ∀ ψ ∈ RegularChart.toRegularPartChart '' A,
      ∀ η ∈ RegularChart.toRegularPartChart '' A, ψ.Compatible η := by
    rintro _ ⟨ψ,_,rfl⟩ _ ⟨η,_,rfl⟩
    exact ψ.compatible_toRegularPartChart_of_transitionsTimeIndependent
      conc.transitionsTimeIndependent η
  have sf := covered_distinguished_potential_joint_smooth R ord A n conc past W
  have smooth (q : ℝ) (hq : q ∈ Ioo a b) : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ (f q) := by
    let t : T := ⟨q,wide ⟨la.trans hq.1,hq.2.trans bu⟩⟩
    let inc (y : φ.Carrier) := (t,y)
    have si : ContMDiff (𝓡 φ.dim) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ inc :=
      contMDiff_const.prodMk contMDiff_id
    have se := φ.toRegularPartChart.contMDiff_toCoveredSpacetime compat
      (mem_image_of_mem _ hφ) hn
    have eq : F ∘ (χ ∘ inc) = f q := funext (actual t)
    rw [← eq]
    exact sf.comp (se.comp si)
  have physical (q : T × φ.Carrier) : Z (χ q) =
      mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J χ q
        (1,-gradientFun (φ.metric q.1) (f q.1) q.2) := by
    have law := field φ hφ hn q
    have eq : (fun y => F (χ (q.1,y))) = f q.1 := funext (actual q.1)
    change Z (χ q) = mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) J χ q
      (1,-gradientFun (φ.metric q.1) (fun y => F (χ (q.1,y))) q.2) at law
    rw [eq] at law
    exact law
  have nativeField := closedNativeChart_calibrated_characteristic_field_smooth R ord past n W φ V
  obtain ⟨Y,clock,velocity,sY,_,_⟩ := smooth_characteristic_suspension_on_time_band
    (fun (q : ℝ) (y : V) => -gradientFun ((φ.metric q).restrictOpen V) (fun y : V => f q y.val) y)
    la ab bu (nativeField.mono (prod_mono band Subset.rfl))
  obtain ⟨e,se,chart,flow⟩ := physical_characteristic_flow_agrees_with_native_chart_suspension
    conc φ hφ hn V la ab bu wide f smooth Z (sZ.of_le (by simp)) physical
    Y sY clock velocity
  obtain ⟨U,d₁,d₂,atU,zero,box⟩ := flow ((p.1 : ℝ),x) ⟨as',sb⟩
  have base : e ((p.1 : ℝ),x) = χ p := chart p.1 ⟨as',sb⟩ x
  let γ (q : ℝ) := (maximalIntegralCurve Y ((p.1 : ℝ),x) (q-(p.1 : ℝ))).2
  have near : ∀ᶠ q in 𝓝 (p.1 : ℝ), q-(p.1 : ℝ) ∈ Ioo d₁ d₂ :=
    ((show Continuous (fun q : ℝ => q-(p.1 : ℝ)) from
      continuous_id.sub continuous_const).tendsto (p.1 : ℝ))
      (by simpa only [sub_self] using isOpen_Ioo.mem_nhds zero)
  refine ⟨φ,hφ,V,γ,band slab,?_,?_⟩
  · filter_upwards [near] with q hq
    have data := box ((p.1 : ℝ),x) atU (q-(p.1 : ℝ)) hq
    have time : (maximalIntegralCurve Y ((p.1 : ℝ),x) (q-(p.1 : ℝ))).1 = q := by
      rw [maximal_suspended_characteristic_time Y (sY.of_le (by simp)) clock _ data.1]
      change (p.1 : ℝ)+(q-(p.1 : ℝ)) = q
      ring
    have pair : (q,γ q) = maximalIntegralCurve Y ((p.1 : ℝ),x) (q-(p.1 : ℝ)) :=
      Prod.ext time.symm rfl
    have law := velocity q (by rw [← time]; exact Ioo_subset_Icc_self data.2.1) (γ q)
    rw [pair] at law
    have sol := isMIntegralCurveOn_maximalIntegralCurve (sY.of_le (by simp))
      (x := ((p.1 : ℝ),x))
    have hd := (sol (q-(p.1 : ℝ)) data.1).hasMFDerivAt
      (isOpen_maximalIntegralCurveInterval.mem_nhds data.1)
    have shift := ((hasDerivAt_id q).sub_const (p.1 : ℝ)).hasFDerivAt.hasMFDerivAt
    have md := ((hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 φ.dim)
      (maximalIntegralCurve Y ((p.1 : ℝ),x) (q-(p.1 : ℝ)))).comp (q-(p.1 : ℝ)) hd).comp q shift
    apply md.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro v
    change ((show ℝ from v)*1) • (Y _).2 = (show ℝ from v) • _
    rw [mul_one,law]
  · filter_upwards [near] with q hq
    have data := box ((p.1 : ℝ),x) atU (q-(p.1 : ℝ)) hq
    have time : (maximalIntegralCurve Y ((p.1 : ℝ),x) (q-(p.1 : ℝ))).1 = q := by
      rw [maximal_suspended_characteristic_time Y (sY.of_le (by simp)) clock _ data.1]
      change (p.1 : ℝ)+(q-(p.1 : ℝ)) = q
      ring
    have inBand : q ∈ Ioo a b := time ▸ data.2.1
    have represented : maximalIntegralCurve Z (χ p) (q-(p.1 : ℝ)) = e (q,γ q) := by
      rw [← base]
      exact data.2.2.2.trans (congrArg e (Prod.ext time rfl))
    refine ⟨band ⟨la.trans inBand.1,inBand.2.trans bu⟩,?_⟩
    change (CoveredRegularSpacetime.nativePoint
      (maximalIntegralCurve Z (χ p) (q-(p.1 : ℝ)))).val = _
    rw [represented,chart q inBand (γ q)]
    rfl

end RicciFlow.VolumeDichotomy
