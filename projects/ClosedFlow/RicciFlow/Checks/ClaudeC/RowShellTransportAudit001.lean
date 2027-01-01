import RicciFlow.Bamler.Structure.ConeLimitRowShellTransport

/-! Axiom audit (Claude C): `RowShellTransportStatement`, Bamler III Claim in the proof of
`Thm_limit_from_almost_cone` (the appeal to `Lem_nu_Pstar_bound`). -/

open RicciFlow.Bamler.Structure

#print RowShellTransportStatement
#check @rowShellTransport
#check @ClosedUnitRicciSource.exists_center_near_of_potential_le
#print axioms rowShellTransport
#print axioms ClosedUnitRicciSource.exists_center_near_of_potential_le
