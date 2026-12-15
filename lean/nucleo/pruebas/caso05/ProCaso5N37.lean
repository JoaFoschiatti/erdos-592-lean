import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg37extra : Nat := tomaNumero% "datos/P5-37.extra"
noncomputable def pg37M : Mundo := presenta baseL 37 pg37extra

private noncomputable def pg37G : Grupo := tomaGrupo% "datos/P5-37.serie"
private theorem pg37Gf0 : pg37G.t.bien pg37M.n pg37M.w := by decide +kernel
private theorem pg37Gf1 : buscar pg37M pg37G.b pg37G.mascara pg37G.t.a pg37G.d.a pg37G.a := by decide +kernel
private theorem pg37Gf2 : buscar pg37M pg37G.b pg37G.mascara pg37G.t.b pg37G.d.b pg37G.l := by decide +kernel
private theorem pg37Gf3 : buscar pg37M pg37G.b pg37G.mascara pg37G.t.c pg37G.d.c pg37G.c := by decide +kernel
private theorem pg37Gf4 : enlaza pg37M pg37G.t pg37G.d 1 pg37G.u := by decide +kernel
private theorem pg37Gf5 : enlaza pg37M pg37G.t pg37G.d 2 pg37G.v := by decide +kernel
private theorem pg37Gf6 : enlaza pg37M pg37G.t pg37G.d 3 pg37G.w := by decide +kernel
private theorem reglaspg37G : Reglas pg37M pg37G :=
  ⟨pg37Gf0,pg37Gf1,pg37Gf2,pg37Gf3,pg37Gf4,pg37Gf5,pg37Gf6⟩

private noncomputable def pg37F : Placa := tomaPlaca% "datos/P5-37.placa"
private theorem pg37Ff0 : pg37F.normal := by decide +kernel
private theorem pg37Ff1 : sinLetras pg37F.n pg37F.nodos := by decide +kernel
private theorem pg37Ff2 : pg37F.giros := by decide +kernel
private theorem pg37Ff3 : seguidas pg37F.m pg37F.nodos pg37F.cola pg37F.reforzar := by decide +kernel
private theorem pg37Ff4 : presenteEn pg37F.n pg37F.nodos pg37F.pago pg37F.acierto := by decide +kernel
private theorem pg37Ff5 : presenteEn pg37F.n pg37F.nodos pg37F.falta pg37F.fallo := by decide +kernel
private theorem pg37Ff6 : buscar pg37M pg37G.b pg37G.mascara pg37F.idiomas pg37F.destinos pg37F.busqueda := by decide +kernel
private theorem pg37Ff7 : saltos pg37M pg37F.n pg37F.nodos pg37F.falta pg37F.idiomas pg37F.destinos := by decide +kernel
private theorem pg37Ff8 : bordes pg37M.n pg37F.n pg37G.t pg37F.nodos pg37F.pago pg37F.cola := by decide +kernel
private theorem pg37Ff9 : pg37F.publica := by decide +kernel
private theorem listapg37F : Lista pg37M pg37G pg37F :=
  ⟨pg37Ff0,pg37Ff1,pg37Ff2,pg37Ff3,pg37Ff4,pg37Ff5,pg37Ff6,pg37Ff7,pg37Ff8,pg37Ff9⟩

private noncomputable def pg37T : TablaProducto := tomaProducto% "datos/P5-37.prod"
private theorem pg37Tf0 : pg37M.w=28 := by decide +kernel
private theorem pg37Tf1 : acaba pg37M.n pg37T.t := by decide +kernel
private theorem pg37Tf2 : registro pg37M.m pg37T.inicio.cant pg37T.t pg37T.inicio.datos := by decide +kernel
private theorem pg37Tf3 : indica pg37M.m pg37T.lista pg37T.inicio.control := by decide +kernel
private theorem pg37Tf4 : carga pg37M.m pg37T.lista pg37T.t pg37T.v pg37T.completar := by decide +kernel
private theorem pg37Tf5 : buscar pg37M pg37T.b pg37T.mascara pg37T.t.a pg37T.d.x pg37T.da := by decide +kernel
private theorem pg37Tf6 : buscar pg37M pg37T.b pg37T.mascara pg37T.t.b pg37T.d.y pg37T.db := by decide +kernel
private theorem pg37Tf7 : enLetra pg37M pg37T.t pg37T.d 1 pg37T.uno := by decide +kernel
private theorem pg37Tf8 : enLetra pg37M pg37T.t pg37T.d 2 pg37T.dos := by decide +kernel
private theorem pg37Tf9 : enLetra pg37M pg37T.t pg37T.d 3 pg37T.tres := by decide +kernel
private theorem pg37Tf10 : porTres pg37M pg37T.t pg37T.v pg37T.d pg37T.separador := by decide +kernel
private theorem prodpg37T : Probada pg37M pg37T :=
  ⟨pg37Tf0,pg37Tf1,pg37Tf2,pg37Tf3,pg37Tf4,pg37Tf5,pg37Tf6,pg37Tf7,pg37Tf8,pg37Tf9,pg37Tf10⟩

private noncomputable def pg37Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-37-0.ped"
private theorem okpg37Y0 : pg37Y0.todas
    (Testigo.ver columnas pg37F.carta pg37T.inicio sinGiros) := by decide +kernel

private noncomputable def pg37Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-37-1.ped"
private theorem okpg37Y1 : pg37Y1.todas
    (Testigo.ver columnas pg37F.carta pg37T.inicio sinGiros) := by decide +kernel

private noncomputable def pg37Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-37-2.ped"
private theorem okpg37Y2 : pg37Y2.todas
    (Testigo.ver columnas pg37F.carta pg37T.inicio sinGiros) := by decide +kernel

private noncomputable def pg37Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-37-3.ped"
private theorem okpg37Y3 : pg37Y3.todas
    (Testigo.ver columnas pg37F.carta pg37T.inicio sinGiros) := by decide +kernel

private noncomputable def pg37Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-37-4.ped"
private theorem okpg37Y4 : pg37Y4.todas
    (Testigo.ver columnas pg37F.carta pg37T.inicio sinGiros) := by decide +kernel

noncomputable def pg37Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg37Y0) (bancoP pg37Y1)) (Coleccion.rama (bancoP pg37Y2) (Coleccion.rama (bancoP pg37Y3) (bancoP pg37Y4))))

theorem pg37Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg37M A 37) :
    Acredita (Excepcion A columnas) pg37Banco := by
  have a := listapg37F.menu reglaspg37G (M:=A) h
  have u := prodpg37T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg37Y0) (aceptaP z a u (no_gira _) okpg37Y1)) (acreditar (aceptaP z a u (no_gira _) okpg37Y2) (acreditar (aceptaP z a u (no_gira _) okpg37Y3) (aceptaP z a u (no_gira _) okpg37Y4))))

#print axioms pg37Verificado

end Particion592.Nucleo.Caso5
