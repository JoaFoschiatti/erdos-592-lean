import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s17 : Sector := tomaSector% "datos/U-s17.sec"
private theorem s17f0 : s17.bien maestro := by decide +kernel
private theorem s17f1 : s17.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s17f2 : s17.busca maestro s17.grupo.t.a s17.grupo.d.a s17.grupo.a := by decide +kernel
private theorem s17f3 : s17.busca maestro s17.grupo.t.b s17.grupo.d.b s17.grupo.l := by decide +kernel
private theorem s17f4 : s17.busca maestro s17.grupo.t.c s17.grupo.d.c s17.grupo.c := by decide +kernel
private theorem s17f5 : enlaza maestro s17.grupo.t s17.grupo.d 1 s17.grupo.u := by decide +kernel
private theorem s17f6 : enlaza maestro s17.grupo.t s17.grupo.d 2 s17.grupo.v := by decide +kernel
private theorem s17f7 : enlaza maestro s17.grupo.t s17.grupo.d 3 s17.grupo.w := by decide +kernel
private theorem s17f8 : exporta maestro s17.grupo.k s17.grupo.t s17.grupo.p := by decide +kernel

private theorem control17 : Completa maestro s17 :=
  ⟨s17f0,s17f1,s17f2,s17f3,s17f4,s17f5,s17f6,s17f7,s17f8⟩

noncomputable def bloque17 : Lote := ⟨s17.grupo.k,s17.grupo.p⟩
theorem valida17 : Lote.vale maestro bloque17 := control17.serie
#print axioms valida17

end Particion592.Nucleo.Superior
