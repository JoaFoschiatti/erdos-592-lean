import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s65 : Sector := tomaSector% "datos/U-s65.sec"
private theorem s65f0 : s65.bien maestro := by decide +kernel
private theorem s65f1 : s65.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s65f2 : s65.busca maestro s65.grupo.t.a s65.grupo.d.a s65.grupo.a := by decide +kernel
private theorem s65f3 : s65.busca maestro s65.grupo.t.b s65.grupo.d.b s65.grupo.l := by decide +kernel
private theorem s65f4 : s65.busca maestro s65.grupo.t.c s65.grupo.d.c s65.grupo.c := by decide +kernel
private theorem s65f5 : enlaza maestro s65.grupo.t s65.grupo.d 1 s65.grupo.u := by decide +kernel
private theorem s65f6 : enlaza maestro s65.grupo.t s65.grupo.d 2 s65.grupo.v := by decide +kernel
private theorem s65f7 : enlaza maestro s65.grupo.t s65.grupo.d 3 s65.grupo.w := by decide +kernel
private theorem s65f8 : exporta maestro s65.grupo.k s65.grupo.t s65.grupo.p := by decide +kernel

private theorem control65 : Completa maestro s65 :=
  ⟨s65f0,s65f1,s65f2,s65f3,s65f4,s65f5,s65f6,s65f7,s65f8⟩

noncomputable def bloque65 : Lote := ⟨s65.grupo.k,s65.grupo.p⟩
theorem valida65 : Lote.vale maestro bloque65 := control65.serie
#print axioms valida65

end Particion592.Nucleo.Superior
