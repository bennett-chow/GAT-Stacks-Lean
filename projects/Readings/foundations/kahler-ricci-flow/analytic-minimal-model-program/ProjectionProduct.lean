/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LiftedVolumes

/-! # Projecting the adapted measure after adjoining a flat factor -/

namespace MeasureTheory

variable {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace T] {σ : Measure X} {V : Measure Z} {f : Z → ℝ} {q : Z → Y}
  {ι : X → Y} {η : X × T → Y × T}

/-- The torus coordinate is unchanged. The spatial projection need not
be injective. Finite adapted mass follows upstairs from the klt exponents. -/
theorem projection_product (mass : σ.map ι =
    (V.withDensity (fun x => ENNReal.ofReal (f x))).map q)
    (mq : Measurable q) (mi : Measurable ι) (mf : Measurable f) (it : Integrable f V)
    (incl : ∀ x, η x = (ι x.1, x.2)) (ν : Measure T) [IsFiniteMeasure ν] :
    (σ.prod ν).map η = ((V.prod ν).withDensity
      (fun z => ENNReal.ofReal (f z.1))).map (Prod.map q id) := by
  have : IsFiniteMeasure (V.withDensity (fun x => ENNReal.ofReal (f x))) :=
    isFiniteMeasure_withDensity_ofReal it.hasFiniteIntegral
  have : IsFiniteMeasure (σ.map ι) := by rw [mass]; infer_instance
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_of_map mi.aemeasurable
  have same : η = Prod.map ι id := funext incl
  rw [same, ← Measure.map_prod_map σ ν mi measurable_id, mass,
    Measure.map_prod_map _ ν mq measurable_id, prod_withDensity_left mf.ennreal_ofReal]

end MeasureTheory
