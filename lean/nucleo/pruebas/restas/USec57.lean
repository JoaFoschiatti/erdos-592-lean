import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s57 : Sector := tomaSector% "datos/U-s57.sec"
private theorem s57f0 : s57.bien maestro := by decide +kernel
private theorem s57f1 : s57.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s57f2 : s57.busca maestro s57.grupo.t.a s57.grupo.d.a s57.grupo.a := by decide +kernel
private theorem s57f3 : s57.busca maestro s57.grupo.t.b s57.grupo.d.b s57.grupo.l := by decide +kernel
private theorem s57f4 : s57.busca maestro s57.grupo.t.c s57.grupo.d.c s57.grupo.c := by decide +kernel
private theorem s57f5 : enlaza maestro s57.grupo.t s57.grupo.d 1 s57.grupo.u := by decide +kernel
private theorem s57f6 : enlaza maestro s57.grupo.t s57.grupo.d 2 s57.grupo.v := by decide +kernel
private theorem s57f7 : enlaza maestro s57.grupo.t s57.grupo.d 3 s57.grupo.w := by decide +kernel
private theorem s57f8 : exporta maestro s57.grupo.k s57.grupo.t s57.grupo.p := by decide +kernel

private theorem control57 : Completa maestro s57 :=
  ⟨s57f0,s57f1,s57f2,s57f3,s57f4,s57f5,s57f6,s57f7,s57f8⟩

noncomputable def bloque57 : Lote := ⟨s57.grupo.k,s57.grupo.p⟩
theorem valida57 : Lote.vale maestro bloque57 := control57.serie
#print axioms valida57

end Particion592.Nucleo.Superior
