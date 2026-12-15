import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s50 : Sector := tomaSector% "datos/U-s50.sec"
private theorem s50f0 : s50.bien maestro := by decide +kernel
private theorem s50f1 : s50.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s50f2 : s50.busca maestro s50.grupo.t.a s50.grupo.d.a s50.grupo.a := by decide +kernel
private theorem s50f3 : s50.busca maestro s50.grupo.t.b s50.grupo.d.b s50.grupo.l := by decide +kernel
private theorem s50f4 : s50.busca maestro s50.grupo.t.c s50.grupo.d.c s50.grupo.c := by decide +kernel
private theorem s50f5 : enlaza maestro s50.grupo.t s50.grupo.d 1 s50.grupo.u := by decide +kernel
private theorem s50f6 : enlaza maestro s50.grupo.t s50.grupo.d 2 s50.grupo.v := by decide +kernel
private theorem s50f7 : enlaza maestro s50.grupo.t s50.grupo.d 3 s50.grupo.w := by decide +kernel
private theorem s50f8 : exporta maestro s50.grupo.k s50.grupo.t s50.grupo.p := by decide +kernel

private theorem control50 : Completa maestro s50 :=
  ⟨s50f0,s50f1,s50f2,s50f3,s50f4,s50f5,s50f6,s50f7,s50f8⟩

noncomputable def bloque50 : Lote := ⟨s50.grupo.k,s50.grupo.p⟩
theorem valida50 : Lote.vale maestro bloque50 := control50.serie
#print axioms valida50

end Particion592.Nucleo.Superior
