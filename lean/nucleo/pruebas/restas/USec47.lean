import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s47 : Sector := tomaSector% "datos/U-s47.sec"
private theorem s47f0 : s47.bien maestro := by decide +kernel
private theorem s47f1 : s47.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s47f2 : s47.busca maestro s47.grupo.t.a s47.grupo.d.a s47.grupo.a := by decide +kernel
private theorem s47f3 : s47.busca maestro s47.grupo.t.b s47.grupo.d.b s47.grupo.l := by decide +kernel
private theorem s47f4 : s47.busca maestro s47.grupo.t.c s47.grupo.d.c s47.grupo.c := by decide +kernel
private theorem s47f5 : enlaza maestro s47.grupo.t s47.grupo.d 1 s47.grupo.u := by decide +kernel
private theorem s47f6 : enlaza maestro s47.grupo.t s47.grupo.d 2 s47.grupo.v := by decide +kernel
private theorem s47f7 : enlaza maestro s47.grupo.t s47.grupo.d 3 s47.grupo.w := by decide +kernel
private theorem s47f8 : exporta maestro s47.grupo.k s47.grupo.t s47.grupo.p := by decide +kernel

private theorem control47 : Completa maestro s47 :=
  ⟨s47f0,s47f1,s47f2,s47f3,s47f4,s47f5,s47f6,s47f7,s47f8⟩

noncomputable def bloque47 : Lote := ⟨s47.grupo.k,s47.grupo.p⟩
theorem valida47 : Lote.vale maestro bloque47 := control47.serie
#print axioms valida47

end Particion592.Nucleo.Superior
