import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s26 : Sector := tomaSector% "datos/U-s26.sec"
private theorem s26f0 : s26.bien maestro := by decide +kernel
private theorem s26f1 : s26.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s26f2 : s26.busca maestro s26.grupo.t.a s26.grupo.d.a s26.grupo.a := by decide +kernel
private theorem s26f3 : s26.busca maestro s26.grupo.t.b s26.grupo.d.b s26.grupo.l := by decide +kernel
private theorem s26f4 : s26.busca maestro s26.grupo.t.c s26.grupo.d.c s26.grupo.c := by decide +kernel
private theorem s26f5 : enlaza maestro s26.grupo.t s26.grupo.d 1 s26.grupo.u := by decide +kernel
private theorem s26f6 : enlaza maestro s26.grupo.t s26.grupo.d 2 s26.grupo.v := by decide +kernel
private theorem s26f7 : enlaza maestro s26.grupo.t s26.grupo.d 3 s26.grupo.w := by decide +kernel
private theorem s26f8 : exporta maestro s26.grupo.k s26.grupo.t s26.grupo.p := by decide +kernel

private theorem control26 : Completa maestro s26 :=
  ⟨s26f0,s26f1,s26f2,s26f3,s26f4,s26f5,s26f6,s26f7,s26f8⟩

noncomputable def bloque26 : Lote := ⟨s26.grupo.k,s26.grupo.p⟩
theorem valida26 : Lote.vale maestro bloque26 := control26.serie
#print axioms valida26

end Particion592.Nucleo.Superior
