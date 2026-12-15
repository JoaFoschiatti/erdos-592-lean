import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s25 : Sector := tomaSector% "datos/U-s25.sec"
private theorem s25f0 : s25.bien maestro := by decide +kernel
private theorem s25f1 : s25.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s25f2 : s25.busca maestro s25.grupo.t.a s25.grupo.d.a s25.grupo.a := by decide +kernel
private theorem s25f3 : s25.busca maestro s25.grupo.t.b s25.grupo.d.b s25.grupo.l := by decide +kernel
private theorem s25f4 : s25.busca maestro s25.grupo.t.c s25.grupo.d.c s25.grupo.c := by decide +kernel
private theorem s25f5 : enlaza maestro s25.grupo.t s25.grupo.d 1 s25.grupo.u := by decide +kernel
private theorem s25f6 : enlaza maestro s25.grupo.t s25.grupo.d 2 s25.grupo.v := by decide +kernel
private theorem s25f7 : enlaza maestro s25.grupo.t s25.grupo.d 3 s25.grupo.w := by decide +kernel
private theorem s25f8 : exporta maestro s25.grupo.k s25.grupo.t s25.grupo.p := by decide +kernel

private theorem control25 : Completa maestro s25 :=
  ⟨s25f0,s25f1,s25f2,s25f3,s25f4,s25f5,s25f6,s25f7,s25f8⟩

noncomputable def bloque25 : Lote := ⟨s25.grupo.k,s25.grupo.p⟩
theorem valida25 : Lote.vale maestro bloque25 := control25.serie
#print axioms valida25

end Particion592.Nucleo.Superior
