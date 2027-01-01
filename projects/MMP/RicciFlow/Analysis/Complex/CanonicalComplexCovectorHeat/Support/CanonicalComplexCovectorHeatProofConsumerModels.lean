/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalComplexCovectorHeatProofConsumerSupport

/-! Whole six-model proof source. Each tail adds actual heat to the SAME upstream
physical witnesses; the new operator and positive-time conclusions are derived here. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorOriginal
open DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatOriginal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
universe uE uM


open Lean Elab Term Meta in
/-- Reuse the literal original geometric arguments from an existing checked law,
then apply an existing theorem to the matching named physical witnesses. -/
elab "heat_model_app% " f:ident " from " law:term : term => do
  let h ← elabTerm law none
  let geometry := (← inferType h).getAppArgs
  unless geometry.size ≥ 10 do throwError "expected the whole original geometric context"
  let fn ← elabTerm (← `(@$f)) none
  let mut ft ← inferType fn
  let mut args : Array Expr := #[]
  while ft.isForall do
    let .forallE n domain body _ := ft | throwError "expected binder"
    let value ← if args.size < 10 then pure geometry[args.size]! else do
      let xs ← heatLiteralLocals #[n]
      pure xs[0]!
    if domain.isSort then
      unless ← isDefEq domain (← inferType value) do throwError "type universe mismatch"
    args := args.push value
    ft := body.instantiate1 value
  return mkAppN (← instantiateMVars fn) args

/-- The flat compact covector has a nonzero actual generator and nonstationary heat. -/
theorem flat_compact_heat (hAirFamily : AirFamily.{0, 0})
    (h : PhysicalComplexCovectorOriginal.FlatCompactConsumer) : FlatCompactHeatConsumer := by
  let g := euclideanMetric (E := ℂ)
  exact heat_cases%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
      α, b, q, hFiber, hL, hData, hAction, hG, htail] h => by
    let := qN
    let := qI
    let := gI
    have hF := hL.2.1
    have hAir := hAirFamily ℂ ℂ g
    have hq := htail.2.2.2.2.2.2.2.2.1
    have hpos := htail.2.2.2.1
    have ht := heat_model_app% nonstationary_tail_from_core from hL
    exact heat_witness_intro%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
      hFiber, hL, hData, hAction, hG, α, b, q, htail, ht]

/-- Round times flat retains its unequal Ricci eigenvalues and nonstationary actual heat. -/
theorem curved_product_heat (hAirFamily : AirFamily.{0, 0})
    (h : PhysicalComplexCovectorOriginal.CurvedProductConsumer) : CurvedProductHeatConsumer := by
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  exact heat_cases%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
      α, b, q, hFiber, hL, hData, hAction, hG, htail] h => by
    let := qN
    let := qI
    let := gI
    have hF := hL.2.1
    have hAir := hAirFamily (ℂ × ℂ) (ℂ × ℂ) g
    have hq := htail.2.2.2.2.2.2.2.2.2.2.2.1
    have hpos := htail.2.2.2.2.2.2.1
    have ht := heat_model_app% nonstationary_tail_from_core from hL
    exact heat_witness_intro%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
      hFiber, hL, hData, hAction, hG, α, b, q, htail, ht]

/-- A truly discontinuous finite-mass covector gains the actual positive-time domain lift. -/
theorem nonsmooth_heat (hAirFamily : AirFamily.{0, 0})
    (h : PhysicalComplexCovectorOriginal.NonsmoothFiniteMassConsumer) : NonsmoothHeatConsumer := by
  let g := euclideanMetric (E := ℂ)
  exact heat_cases%[hg, qN, qI, Ar, Rr, Q, F, q, hFiber, hL,
      hsection, hdisc, hpair, hfinite, hnorm, hpos, hq, hrest] h => by
    let := qN
    let := qI
    exact heat_cases%[B, C, H, hData, hAction] hL.2.2.2 => by
      have hmake := hL.2.2.1
      exact heat_cases%[gI, K, P, hG]
          (heat_checked_app% hmake [B, C, H, hData, hAction]) => by
        let := gI
        have hF := hL.2.1
        have hAir := hAirFamily ℂ ℂ g
        have ht := heat_model_app% smoothing_tail_from_nonzero from hL
        exact heat_witness_intro%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
          hFiber, hL, hData, hAction, hG, q, hsection, hdisc, hpair, hpos, ht]

/-- Actual compact df and dC f evolve by the same one-form heat with sign -i/2. -/
theorem dc_one_form_heat (hAirFamily : AirFamily.{0, 0})
    (h : PhysicalComplexCovectorOriginal.DCCompactScalarConsumer) : DCOneFormHeatConsumer := by
  let g := euclideanMetric (E := ℂ)
  exact heat_cases%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
      f, α, β, q, q', hFiber, hL, hData, hAction, hG, htail] h => by
    let := qN
    let := qI
    let := gI
    have hF := hL.2.1
    have hAir := hAirFamily ℂ ℂ g
    have hm := (hData.2.2.1.2.2.2.2.2.1 α).1
    have hq : F (oneL2 B α) = rawClass g q := by
      rw [← hm, ← hG.2.2.2.2.2.2.2.2.2.2.2.1]
      exact htail.2.2.2.2.2.2.2.2.1
    have hpos := htail.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have horbit := heat_model_app% nonstationary_tail_from_core from hL
    have hscale := htail.2.2.2.2.2.2.2.2.2.2.1
    have ht := heat_model_app% dc_tail_from_same_orbit from hL
    exact heat_witness_intro%[hg, qN, qI, Ar, Rr, Q, F, B, C, H, gI, K, P,
      hFiber, hL, hData, hAction, hG, f, α, β, q, q', htail, ht]

/-- The inhabited rank-zero native model has exactly zero quotient, graph and heat. -/
theorem zero_dimension_heat (hAirFamily : AirFamily.{0, 0})
    (h : PhysicalComplexCovectorOriginal.ZeroDimensionConsumer) : ZeroDimensionHeatConsumer := by
  let g := euclideanMetric (E := EuclideanSpace ℂ (Fin 0))
  exact heat_cases%[hn, hg, hNative, hq, hz] h => by
    have hAir := hAirFamily (EuclideanSpace ℂ (Fin 0)) (EuclideanSpace ℂ (Fin 0)) g
    have ht := heat_model_app% zero_model_from_native from hNative
    exact heat_witness_intro%[hn, ht]

/-- Empty keeps its original positive-dimensional atlas and actual zero physical heat. -/
theorem empty_heat (hAirFamily : AirFamily.{0, 0})
    (h : PhysicalComplexCovectorOriginal.EmptyConsumer) : EmptyHeatConsumer := by
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  let : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  exact heat_cases%[hn, g, hg, hNative, hq, hz] h => by
    have hAir := hAirFamily ℂ Empty g
    have ht := heat_model_app% zero_model_from_native from hNative
    exact heat_witness_intro%[hn, g, ht]

/-- Every approved genuine and degenerate model follows from its original quotient model. -/
theorem consumer_contract (hQ : PhysicalComplexCovectorOriginal.FullContract.{0, 0})
    (hAir : AirFamily.{0, 0}) : CanonicalComplexCovectorHeatOriginal.ConsumerContract := by
  rcases hQ.2 with ⟨hf, hc, hn, hd, hz, he⟩
  exact ⟨flat_compact_heat hAir hf, curved_product_heat hAir hc, nonsmooth_heat hAir hn,
    dc_one_form_heat hAir hd, zero_dimension_heat hAir hz, empty_heat hAir he⟩

/-- The entire original geometric family and all six consumer conclusions. -/
theorem full_contract : CanonicalComplexCovectorHeatOriginal.FullContract.{uE, uM} :=
  ⟨geometric_family, consumer_contract⟩
end DifferentialGeometry.ComplexDifferential.CanonicalComplexCovectorHeatProof
