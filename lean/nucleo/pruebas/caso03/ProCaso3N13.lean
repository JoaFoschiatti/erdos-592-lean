import LocCaso3
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso3
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg13extra : Nat := tomaNumero% "datos/P3-13.extra"
noncomputable def pg13M : Mundo := presenta baseL 13 pg13extra

private noncomputable def pg13G : Grupo := tomaGrupo% "datos/P3-13.serie"
private theorem pg13Gf0 : pg13G.t.bien pg13M.n pg13M.w := by decide +kernel
private theorem pg13Gf1 : buscar pg13M pg13G.b pg13G.mascara pg13G.t.a pg13G.d.a pg13G.a := by decide +kernel
private theorem pg13Gf2 : buscar pg13M pg13G.b pg13G.mascara pg13G.t.b pg13G.d.b pg13G.l := by decide +kernel
private theorem pg13Gf3 : buscar pg13M pg13G.b pg13G.mascara pg13G.t.c pg13G.d.c pg13G.c := by decide +kernel
private theorem pg13Gf4 : enlaza pg13M pg13G.t pg13G.d 1 pg13G.u := by decide +kernel
private theorem pg13Gf5 : enlaza pg13M pg13G.t pg13G.d 2 pg13G.v := by decide +kernel
private theorem pg13Gf6 : enlaza pg13M pg13G.t pg13G.d 3 pg13G.w := by decide +kernel
private theorem reglaspg13G : Reglas pg13M pg13G :=
  ⟨pg13Gf0,pg13Gf1,pg13Gf2,pg13Gf3,pg13Gf4,pg13Gf5,pg13Gf6⟩

private noncomputable def pg13F : Placa := tomaPlaca% "datos/P3-13.placa"
private theorem pg13Ff0 : pg13F.normal := by decide +kernel
private theorem pg13Ff1 : sinLetras pg13F.n pg13F.nodos := by decide +kernel
private theorem pg13Ff2 : pg13F.giros := by decide +kernel
private theorem pg13Ff3 : seguidas pg13F.m pg13F.nodos pg13F.cola pg13F.reforzar := by decide +kernel
private theorem pg13Ff4 : presenteEn pg13F.n pg13F.nodos pg13F.pago pg13F.acierto := by decide +kernel
private theorem pg13Ff5 : presenteEn pg13F.n pg13F.nodos pg13F.falta pg13F.fallo := by decide +kernel
private theorem pg13Ff6 : buscar pg13M pg13G.b pg13G.mascara pg13F.idiomas pg13F.destinos pg13F.busqueda := by decide +kernel
private theorem pg13Ff7 : saltos pg13M pg13F.n pg13F.nodos pg13F.falta pg13F.idiomas pg13F.destinos := by decide +kernel
private theorem pg13Ff8 : bordes pg13M.n pg13F.n pg13G.t pg13F.nodos pg13F.pago pg13F.cola := by decide +kernel
private theorem pg13Ff9 : pg13F.publica := by decide +kernel
private theorem listapg13F : Lista pg13M pg13G pg13F :=
  ⟨pg13Ff0,pg13Ff1,pg13Ff2,pg13Ff3,pg13Ff4,pg13Ff5,pg13Ff6,pg13Ff7,pg13Ff8,pg13Ff9⟩

private noncomputable def pg13T : TablaProducto := tomaProducto% "datos/P3-13.prod"
private theorem pg13Tf0 : pg13M.w=28 := by decide +kernel
private theorem pg13Tf1 : acaba pg13M.n pg13T.t := by decide +kernel
private theorem pg13Tf2 : registro pg13M.m pg13T.inicio.cant pg13T.t pg13T.inicio.datos := by decide +kernel
private theorem pg13Tf3 : indica pg13M.m pg13T.lista pg13T.inicio.control := by decide +kernel
private theorem pg13Tf4 : carga pg13M.m pg13T.lista pg13T.t pg13T.v pg13T.completar := by decide +kernel
private theorem pg13Tf5 : buscar pg13M pg13T.b pg13T.mascara pg13T.t.a pg13T.d.x pg13T.da := by decide +kernel
private theorem pg13Tf6 : buscar pg13M pg13T.b pg13T.mascara pg13T.t.b pg13T.d.y pg13T.db := by decide +kernel
private theorem pg13Tf7 : enLetra pg13M pg13T.t pg13T.d 1 pg13T.uno := by decide +kernel
private theorem pg13Tf8 : enLetra pg13M pg13T.t pg13T.d 2 pg13T.dos := by decide +kernel
private theorem pg13Tf9 : enLetra pg13M pg13T.t pg13T.d 3 pg13T.tres := by decide +kernel
private theorem pg13Tf10 : porTres pg13M pg13T.t pg13T.v pg13T.d pg13T.separador := by decide +kernel
private theorem prodpg13T : Probada pg13M pg13T :=
  ⟨pg13Tf0,pg13Tf1,pg13Tf2,pg13Tf3,pg13Tf4,pg13Tf5,pg13Tf6,pg13Tf7,pg13Tf8,pg13Tf9,pg13Tf10⟩

private noncomputable def pg13Y0 : Coleccion Testigo := tomaTestigos% "datos/P3-13-0.ped"
private theorem okpg13Y0 : pg13Y0.todas
    (Testigo.ver columnas pg13F.carta pg13T.inicio sinGiros) := by decide +kernel

private noncomputable def pg13Y1 : Coleccion Testigo := tomaTestigos% "datos/P3-13-1.ped"
private theorem okpg13Y1 : pg13Y1.todas
    (Testigo.ver columnas pg13F.carta pg13T.inicio sinGiros) := by decide +kernel

private noncomputable def pg13Y2 : Coleccion Testigo := tomaTestigos% "datos/P3-13-2.ped"
private theorem okpg13Y2 : pg13Y2.todas
    (Testigo.ver columnas pg13F.carta pg13T.inicio sinGiros) := by decide +kernel

private noncomputable def pg13Y3 : Coleccion Testigo := tomaTestigos% "datos/P3-13-3.ped"
private theorem okpg13Y3 : pg13Y3.todas
    (Testigo.ver columnas pg13F.carta pg13T.inicio sinGiros) := by decide +kernel

private noncomputable def pg13Y4 : Coleccion Testigo := tomaTestigos% "datos/P3-13-4.ped"
private theorem okpg13Y4 : pg13Y4.todas
    (Testigo.ver columnas pg13F.carta pg13T.inicio sinGiros) := by decide +kernel

noncomputable def pg13Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg13Y0) (bancoP pg13Y1)) (Coleccion.rama (bancoP pg13Y2) (Coleccion.rama (bancoP pg13Y3) (bancoP pg13Y4))))

theorem pg13Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg13M A 13) :
    Acredita (Excepcion A columnas) pg13Banco := by
  have a := listapg13F.menu reglaspg13G (M:=A) h
  have u := prodpg13T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg13Y0) (aceptaP z a u (no_gira _) okpg13Y1)) (acreditar (aceptaP z a u (no_gira _) okpg13Y2) (acreditar (aceptaP z a u (no_gira _) okpg13Y3) (aceptaP z a u (no_gira _) okpg13Y4))))

#print axioms pg13Verificado

end Particion592.Nucleo.Caso3
