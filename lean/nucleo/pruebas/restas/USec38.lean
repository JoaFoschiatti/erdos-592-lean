import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s38 : Sector := tomaSector% "datos/U-s38.sec"
private theorem s38f0 : s38.bien maestro := by decide +kernel
private theorem s38f1 : s38.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s38f2 : s38.busca maestro s38.grupo.t.a s38.grupo.d.a s38.grupo.a := by decide +kernel
private theorem s38f3 : s38.busca maestro s38.grupo.t.b s38.grupo.d.b s38.grupo.l := by decide +kernel
private theorem s38f4 : s38.busca maestro s38.grupo.t.c s38.grupo.d.c s38.grupo.c := by decide +kernel
private theorem s38f5 : enlaza maestro s38.grupo.t s38.grupo.d 1 s38.grupo.u := by decide +kernel
private theorem s38f6 : enlaza maestro s38.grupo.t s38.grupo.d 2 s38.grupo.v := by decide +kernel
private theorem s38f7 : enlaza maestro s38.grupo.t s38.grupo.d 3 s38.grupo.w := by decide +kernel
private theorem s38f8 : exporta maestro s38.grupo.k s38.grupo.t s38.grupo.p := by decide +kernel

private theorem control38 : Completa maestro s38 :=
  ⟨s38f0,s38f1,s38f2,s38f3,s38f4,s38f5,s38f6,s38f7,s38f8⟩

noncomputable def bloque38 : Lote := ⟨s38.grupo.k,s38.grupo.p⟩
theorem valida38 : Lote.vale maestro bloque38 := control38.serie
#print axioms valida38

end Particion592.Nucleo.Superior
