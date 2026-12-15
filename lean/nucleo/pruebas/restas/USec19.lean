import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s19 : Sector := tomaSector% "datos/U-s19.sec"
private theorem s19f0 : s19.bien maestro := by decide +kernel
private theorem s19f1 : s19.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s19f2 : s19.busca maestro s19.grupo.t.a s19.grupo.d.a s19.grupo.a := by decide +kernel
private theorem s19f3 : s19.busca maestro s19.grupo.t.b s19.grupo.d.b s19.grupo.l := by decide +kernel
private theorem s19f4 : s19.busca maestro s19.grupo.t.c s19.grupo.d.c s19.grupo.c := by decide +kernel
private theorem s19f5 : enlaza maestro s19.grupo.t s19.grupo.d 1 s19.grupo.u := by decide +kernel
private theorem s19f6 : enlaza maestro s19.grupo.t s19.grupo.d 2 s19.grupo.v := by decide +kernel
private theorem s19f7 : enlaza maestro s19.grupo.t s19.grupo.d 3 s19.grupo.w := by decide +kernel
private theorem s19f8 : exporta maestro s19.grupo.k s19.grupo.t s19.grupo.p := by decide +kernel

private theorem control19 : Completa maestro s19 :=
  ⟨s19f0,s19f1,s19f2,s19f3,s19f4,s19f5,s19f6,s19f7,s19f8⟩

noncomputable def bloque19 : Lote := ⟨s19.grupo.k,s19.grupo.p⟩
theorem valida19 : Lote.vale maestro bloque19 := control19.serie
#print axioms valida19

end Particion592.Nucleo.Superior
