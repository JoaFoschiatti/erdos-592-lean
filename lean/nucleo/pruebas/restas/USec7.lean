import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s7 : Sector := tomaSector% "datos/U-s7.sec"
private theorem s7f0 : s7.bien maestro := by decide +kernel
private theorem s7f1 : s7.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s7f2 : s7.busca maestro s7.grupo.t.a s7.grupo.d.a s7.grupo.a := by decide +kernel
private theorem s7f3 : s7.busca maestro s7.grupo.t.b s7.grupo.d.b s7.grupo.l := by decide +kernel
private theorem s7f4 : s7.busca maestro s7.grupo.t.c s7.grupo.d.c s7.grupo.c := by decide +kernel
private theorem s7f5 : enlaza maestro s7.grupo.t s7.grupo.d 1 s7.grupo.u := by decide +kernel
private theorem s7f6 : enlaza maestro s7.grupo.t s7.grupo.d 2 s7.grupo.v := by decide +kernel
private theorem s7f7 : enlaza maestro s7.grupo.t s7.grupo.d 3 s7.grupo.w := by decide +kernel
private theorem s7f8 : exporta maestro s7.grupo.k s7.grupo.t s7.grupo.p := by decide +kernel

private theorem control7 : Completa maestro s7 :=
  ⟨s7f0,s7f1,s7f2,s7f3,s7f4,s7f5,s7f6,s7f7,s7f8⟩

noncomputable def bloque7 : Lote := ⟨s7.grupo.k,s7.grupo.p⟩
theorem valida7 : Lote.vale maestro bloque7 := control7.serie
#print axioms valida7

end Particion592.Nucleo.Superior
